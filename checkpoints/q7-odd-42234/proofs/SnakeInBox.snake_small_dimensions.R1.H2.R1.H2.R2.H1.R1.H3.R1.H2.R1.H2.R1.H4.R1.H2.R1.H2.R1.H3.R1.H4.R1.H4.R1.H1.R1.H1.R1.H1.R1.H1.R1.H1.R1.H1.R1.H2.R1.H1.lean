import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68726792429613) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 3359035) (lf 127005875364007) (lf 127005875364007)) (lf 106115557187741) (lf 135804653084887)) (node (node (lf 30238247673875) (lf 141303419363505) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288703013) (lf 3490145) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 102815008776339) (lf 1711436586065559612) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080969475564880040) (lf 102264782405656) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15638143185) (lf 6913024067)) (node (node (lf 123708011454621) (lf 3162391) (lf 123708011454621) (lf 123708011454621)) (node (lf 3825541145) (lf 136353669906516) (lf 3825541145) (lf 3825541145)) (lf 13893198023) (lf 66527500754985))) (node (node (node (lf 147339658756124) (lf 139104396091597) (lf 147339658756124) (lf 147339658756124)) (node (lf 89464347826477860678582280) (lf 3522881) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356211743) (lf 66526963769429)) (node (node (lf 118209782161559) (lf 811091) (lf 118209782161559) (lf 118209782161559)) (node (lf 15906349229) (lf 3391851) (lf 15906349229) (lf 15906349229)) (lf 1017924579749298371) (lf 53332690001951)) (node (node (lf 85837127663781805736280084) (lf 141303956250817) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 837769598262853778) (lf 116559507521576) (lf 837769598262853778) (lf 837769598262853778)) (lf 113813212455107) (lf 59930162520133)) (node (node (lf 12013838499) (lf 3178785) (lf 12013838499) (lf 12013838499)) (node (lf 136901614182553) (lf 1785946) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 136905372803301))) (node (node (node (lf 3422724115) (lf 61030076833871) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123428) (lf 3342667) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 123709622493337)) (node (node (lf 84628054252196339615170568) (lf 206716307046488) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040468655) (lf 3482023) (lf 16040468655) (lf 16040468655)) (lf 15369674949) (lf 1843297)) (node (node (lf 4228112407) (lf 3350935) (lf 4228112407) (lf 4228112407)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (lf 6241755211) (lf 1062977070778040484)) (node (node (lf 10773348923201055662114) (lf 3227943) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 105016045559979) (lf 136354877866086) (lf 105016045559979) (lf 105016045559979)) (lf 51133264076883) (lf 109412288176133265261609002))) (node (node (node (lf 46731190509587) (lf 1974385) (lf 46731190509587) (lf 46731190509587)) (node (lf 102815948431523) (lf 3473751) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 104576584816600607743361050)) (node (node (lf 7969822190145161560200) (lf 1121531562716496056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11215908654132681343016) (lf 3162491) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 35736342749209) (lf 3293453) (lf 35736342749209) (lf 35736342749209)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1695823) (lf 131407143526599)) (node (node (lf 30239724199971) (lf 3178801) (lf 30239724199971) (lf 30239724199971)) (lf 35738222026781) (lf 118761551593620) (lf 1941613)))) (node (node (node (node (lf 1335443) (lf 132507057873125) (lf 1335443) (lf 1335443)) (node (lf 1035927981531660455) (lf 3178813) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 139101174472877) (lf 1108007568621101254)) (node (node (lf 47832447000599) (lf 132507057660081) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315234853) (lf 3391845) (lf 7315234853) (lf 7315234853)) (lf 5570601027) (lf 68725987057741)) (node (node (lf 837756402579759250) (lf 17181941996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417827) (lf 119856968712216) (lf 417827) (lf 417827)) (lf 1044953874094915720) (lf 15504023779)) (node (node (lf 1008911880453079196) (lf 3375385) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 66524816023593) (lf 123159664394326) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 66528037642281))) (node (node (node (lf 13691617436) (lf 9298240007368016167116) (lf 13691617436) (lf 13691617436)) (node (lf 92919941079177) (lf 3490115) (lf 92919941079177) (lf 92919941079177)) (lf 11732417495893935505438) (lf 123709622509781)) (node (node (lf 118209782210711) (lf 2023651) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719399) (lf 3195245) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 12913153249393488019486)) (node (node (lf 10805813397) (lf 1157563659344281792) (lf 10805813397) (lf 10805813397)) (node (lf 4094058533) (lf 126455112319016) (lf 4094058533) (lf 4094058533)) (lf 129206375243971) (lf 59930162274341)) (node (node (lf 15235080355) (lf 3293473) (lf 15235080355) (lf 15235080355)) (node (lf 1116998273120665752) (lf 131956428636256) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16175079633) (lf 136904835899561))) (node (node (node (lf 5570224147) (lf 132507192090855) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034107016) (lf 3211601) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260913) (lf 16711950553)) (node (node (lf 101715094462613) (lf 1693419987324829752) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226791) (lf 3424627) (lf 12819226791) (lf 12819226791)) (lf 47834057990211) (lf 53332555800657)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 11437260579666835849238) (lf 1490998) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 1892455)) (node (node (lf 125905692598437) (lf 3424553) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399583387) (lf 136355146301546) (lf 103916399583387) (lf 103916399583387)) (lf 51132995624981) (lf 109412288176132714901618730))) (node (node (node (lf 5704458261) (lf 62129722695761) (lf 5704458261) (lf 5704458261)) (node (lf 129204361715875) (lf 3391835) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 14899962010)) (node (node (lf 50029859659795) (lf 8389615707) (lf 50029859659795) (lf 50029859659795)) (node (lf 106114751783085) (lf 3309947) (lf 106114751783085) (lf 106114751783085)) (lf 1035945575865442498) (lf 1153045214564909264)) (node (node (lf 53328528777241) (lf 3244303) (lf 53328528777241) (lf 53328528777241)) (node (lf 3825655849) (lf 126456722931776) (lf 3825655849) (lf 3825655849)) (lf 7449747535) (lf 9076870068535266394310)) (node (node (lf 10846928735012546469922) (lf 3326257) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 8389107771) (lf 118761551593620) (lf 62129722712109)))) (node (node (node (node (lf 1122313) (lf 139104127639781) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 3162431) (lf 26940786663433) (lf 26940786663433)) (lf 1135012671898730652) (lf 1108007568553853078)) (node (node (lf 47832447049751) (lf 9445818464107210014896) (lf 47832447049751) (lf 47832447049751)) (node (lf 11611234469) (lf 3539301) (lf 11611234469) (lf 11611234469)) (lf 6644359235) (lf 105180088500219139439820828)) (node (node (lf 1946378261) (lf 140754468831420) (lf 1946378261) (lf 1946378261)) (node (lf 3691405331) (lf 128653061865496) (lf 3691405331) (lf 3691405331)) (lf 50032947060803) (lf 15772475619)) (node (node (lf 2885984291) (lf 3522841) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719513) (lf 131955757547606) (lf 106115288719513) (lf 106115288719513)) (lf 53331750412365) (lf 15638257893))) (node (node (node (lf 148439304618014) (lf 9298226494919463764140) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160359) (lf 3162439) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405487) (lf 15101272279)) (node (node (lf 963870386419851410) (lf 16712130791) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243499) (lf 3211631) (lf 4228243499) (lf 4228243499)) (lf 13758931139) (lf 123710025195679)) (node (node (lf 1302559) (lf 3162371) (lf 1302559) (lf 1302559)) (node (lf 4094107669) (lf 138549740404776) (lf 4094107669) (lf 4094107669)) (lf 129207314800843) (lf 13134568224772871192612)) (node (node (lf 1351717) (lf 3457315) (lf 1351717) (lf 1351717)) (node (lf 67624193466427) (lf 126459138850916) (lf 67624193466427) (lf 67624193466427)) (lf 5704933443) (lf 16175145129))) (node (node (node (lf 10403094675) (lf 132507192058031) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 3391829) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 1794139)) (node (node (lf 101715094446217) (lf 136905775325369) (lf 101715094446217) (lf 101715094446217)) (node (lf 1450033) (lf 3252619) (lf 1450033) (lf 1450033)) (lf 1468220762757849154) (lf 12986944728738600517664)) (node (node (lf 12819095707) (lf 3211529) (lf 12819095707) (lf 12819095707)) (node (lf 105015777091751) (lf 119859250413626) (lf 105015777091751) (lf 105015777091751)) (lf 100344827939109294114947140) (lf 61029808136231)) (node (node (lf 125355869667493) (lf 3162411) (lf 125355869667493) (lf 125355869667493)) (node (lf 855787295844221098) (lf 138554572243056) (lf 855787295844221098) (lf 855787295844221098)) (lf 48933972254741) (lf 131407411962059))) (node (node (node (lf 117108257235091) (lf 13577312605488510795824) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053937981860438178) (lf 3342685) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 53332555817045)) (node (node (lf 10404368998033204142098) (lf 8255135803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607919) (lf 3416479) (lf 132504104607919) (lf 132504104607919)) (lf 13356277897) (lf 9445746397715736690848)) (node (node (lf 10625756950164884652056) (lf 3358995) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35737953558553) (lf 1572928) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 9076870068535266164902)) (node (node (lf 100616656707747) (lf 3473717) (lf 100616656707747) (lf 100616656707747)) (lf 4362575901) (lf 52232641372183) (lf 68726792478797)))) (node (node (node (node (lf 11275534473) (lf 139104127639725) (lf 11275534473) (lf 11275534473)) (node (lf 89462576903014139050622984) (lf 3350935) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244535) (lf 48934106603545)) (node (node (lf 100615582834835) (lf 9445818463007429755056) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685025453) (lf 3457383) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 6241394717) (lf 141304224686305) (lf 6241394717) (lf 6241394717)) (node (lf 12282388643) (lf 1245208) (lf 12282388643) (lf 12282388643)) (lf 58829979607107) (lf 15772442787)) (node (node (lf 6644129827) (lf 3277083) (lf 6644129827) (lf 6644129827)) (node (lf 136901614297241) (lf 123159932829786) (lf 136901614297241) (lf 136901614297241)) (lf 1513271052884099148) (lf 132506789404841))) (node (node (node (lf 13825851550) (lf 62129856929871) (lf 13825851550) (lf 13825851550)) (node (lf 128105521160357) (lf 3162443) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309487) (lf 14564384921)) (node (node (lf 48929945346069) (lf 16577781943) (lf 48929945346069) (lf 48929945346069)) (node (lf 91277957943850287122169894) (lf 3375473) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 6375612447) (lf 3227907) (lf 6375612447) (lf 6375612447)) (node (lf 1387139474911428628) (lf 116560447045686) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 1053962173398221003) (lf 130307766132901)) (node (node (lf 3020234789) (lf 3309861) (lf 3020234789) (lf 3020234789)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151123) (lf 59930565173323))) (node (node (node (lf 12013756563) (lf 1080995317913796782) (lf 12013756563) (lf 12013756563)) (node (lf 10994736881380318609451) (lf 3539285) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421873) (lf 50033349713947)) (node (node (lf 7969714099905612644488) (lf 136904835801273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737416605737) (lf 3449251) (lf 35737416605737) (lf 35737416605737)) (lf 15503777987) (lf 123710025179345)) (node (node (lf 14966841503) (lf 3178765) (lf 14966841503) (lf 14966841503)) (node (lf 7010591510958326464662) (lf 131953878499386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027432133) (lf 13208364209916567142438)) (node (node (lf 56627600613411) (lf 3309867) (lf 56627600613411) (lf 56627600613411)) (node (lf 855786745484361882) (lf 2064508) (lf 855786745484361882) (lf 855786745484361882)) (lf 12544182333624451366932) (lf 1071986469458690218))) (node (node (node (lf 116558434312338) (lf 132507192107217) (lf 116558434312338) (lf 116558434312338)) (node (lf 3288703019) (lf 3342687) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 120407194837147) (lf 68727732019261) (lf 120407194837147) (lf 120407194837147)) (node (lf 132504104607913) (lf 3539325) (lf 132504104607913) (lf 132504104607913)) (lf 14564335813) (lf 7181475939)) (node (node (lf 123705863954585) (lf 3178773) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279136281) (lf 125358553464916) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 66527500755045)) (node (node (lf 127005875314855) (lf 3408183) (lf 127005875314855) (lf 127005875314855)) (lf 8389107757) (lf 12617969311018801217558) (lf 62129722662957))))) (node (node (node (node (node (lf 548883) (lf 110016382146554406048989228) (lf 548883) (lf 548883)) (node (lf 819750800968704162) (lf 3391803) (lf 819750800968704162) (lf 819750800968704162)) (lf 139101174472891) (lf 122610110881943)) (node (node (lf 47830433718291) (lf 141303419347177) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094042157) (lf 3514795) (lf 4094042157) (lf 4094042157)) (lf 1597507) (lf 53332555767885)) (node (node (lf 120407194820755) (lf 14020088513050138345532) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466419) (lf 105563317338136) (lf 1466419) (lf 1466419)) (lf 1044953874766020804) (lf 6913024035)) (node (node (lf 123708011454617) (lf 3211543) (lf 123708011454617) (lf 123708011454617)) (node (lf 8120639529) (lf 138552693194836) (lf 8120639529) (lf 8120639529)) (lf 14966972619) (lf 66528037642341))) (node (node (node (lf 1417373) (lf 139104396091565) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 3547567) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 34638576148527) (lf 53332287332377)) (node (node (lf 100615985488019) (lf 811059) (lf 100615985488019) (lf 100615985488019)) (node (lf 8707709976289488486564) (lf 3441003) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 52232909938767)) (node (node (lf 10805813403) (lf 141303956119745) (lf 10805813403) (lf 10805813403)) (node (lf 4094107699) (lf 117659019165736) (lf 4094107699) (lf 4094107699)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 15235063971) (lf 3211553) (lf 15235063971) (lf 15235063971)) (node (lf 864792845495894168) (lf 125359358771296) (lf 864792845495894168) (lf 864792845495894168)) (lf 15101206733) (lf 16175145189))) (node (node (node (lf 5570207763) (lf 61030076833839) (lf 5570207763) (lf 5570207763)) (node (lf 8560081976655523119240) (lf 3490125) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144030826654) (lf 16711885013)) (node (node (lf 84628054252200188107210760) (lf 206716307046456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11745452199) (lf 3506545) (lf 11745452199) (lf 11745452199)) (lf 125908377247941) (lf 53332690051153)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (node (lf 11437260579666835947558) (lf 131953610063926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497035) (lf 1044961022799544484)) (node (node (lf 95119098552483) (lf 3309863) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559963) (lf 138553901154406) (lf 105016045559963) (lf 105016045559963)) (lf 48933972369477) (lf 109411845445267746617638954))) (node (node (node (lf 5704425491) (lf 62129856946257) (lf 5704425491) (lf 5704425491)) (node (lf 129204227498147) (lf 3490135) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 104576584825607806998102042)) (node (node (lf 1269787) (lf 9445854497302006923448) (lf 1269787) (lf 1269787)) (node (lf 11216124826914795126824) (lf 3187075) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 53328528793625) (lf 3326221) (lf 53328528793625) (lf 53328528793625)) (node (lf 9076653868811560468630) (lf 117660629778496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5436465227) (lf 135805726941383)) (node (node (lf 56628003266595) (lf 3211569) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311931) (lf 14497259668) (lf 62129722712165)))) (node (node (node (node (lf 1597587) (lf 139104396091627) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 3244349) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 139101174472861) (lf 999917878962077846)) (node (node (lf 30238650327059) (lf 141303419314353) (lf 30238650327059) (lf 30238650327059)) (node (lf 7315365933) (lf 3424613) (lf 7315365933) (lf 7315365933)) (lf 6644342851) (lf 68725987057693)) (node (node (lf 981871590655615122) (lf 140754468831420) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 123155503644696) (lf 417811) (lf 417811)) (lf 1044953874766020744) (lf 15772459235)) (node (node (lf 1008911880453079192) (lf 3408153) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 66524816023577) (lf 125358687682646) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 13282196226605860028456))) (node (node (node (lf 385055) (lf 9298240007368016167084) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 3178821) (lf 101716705222823) (lf 101716705222823)) (lf 11732417495893667069982) (lf 14564384981)) (node (node (lf 819742003801809042) (lf 2023603) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228259887) (lf 3309933) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 12913148743045081579550)) (node (node (lf 12684894365) (lf 1157563659344150720) (lf 12684894365) (lf 12684894365)) (node (lf 4094058517) (lf 128654135607336) (lf 4094058517) (lf 4094058517)) (lf 129207314784459) (lf 13134568226422340206660)) (node (node (lf 12013887651) (lf 3326241) (lf 12013887651) (lf 12013887651)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (lf 1080987069898670284) (lf 15638241449))) (node (node (node (lf 5570256915) (lf 132507192090831) (lf 5570256915) (lf 5570256915)) (node (lf 1400875) (lf 3244369) (lf 1400875) (lf 1400875)) (lf 35738356260897) (lf 15101272217)) (node (node (lf 101715094462601) (lf 141303956300009) (lf 101715094462601) (lf 101715094462601)) (node (lf 16040452263) (lf 3473779) (lf 16040452263) (lf 16040452263)) (lf 56630151012419) (lf 53332555735073)) (node (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (node (lf 105015777091763) (lf 105565599039546) (lf 105015777091763) (lf 105015777091763)) (lf 6241755205) (lf 57731273482311)) (node (node (lf 94569275629730) (lf 3457321) (lf 94569275629730) (lf 94569275629730)) (node (lf 105015911276699) (lf 138554169589866) (lf 105015911276699) (lf 105015911276699)) (lf 46734814781461) (lf 131407546245323))) (node (node (node (lf 5704491029) (lf 62129722499121) (lf 5704491029) (lf 5704491029)) (node (lf 129205167055019) (lf 3440987) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 122060489179290)) (node (node (lf 50031738740763) (lf 8389615675) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030849709) (lf 3342715) (lf 132503030849709) (lf 132503030849709)) (lf 14027382981) (lf 1013431976446263456)) (node (node (lf 53330676293661) (lf 3260687) (lf 53330676293661) (lf 53330676293661)) (node (lf 3825655833) (lf 128655746220096) (lf 3825655833) (lf 3825655833)) (lf 5302214727) (lf 9076870068535266394278)) (node (node (lf 10847144907794660253730) (lf 3375413) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 68723570860077) (lf 1761367) (lf 68726792478821)))) (node (node (node (node (lf 17716936713) (lf 130307900350669) (lf 17716936713) (lf 17716936713)) (node (lf 57727112241161) (lf 3211583) (lf 57727112241161) (lf 57727112241161)) (lf 1135011022429847708) (lf 1777753)) (node (node (lf 10256632915856673923090) (lf 8892402629997261095088) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12684992683) (lf 3359079) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 105181121531399715726917660)) (node (node (lf 6241361947) (lf 141304224751857) (lf 6241361947) (lf 6241361947)) (node (lf 3959840803) (lf 131951596797976) (lf 3959840803) (lf 3959840803)) (lf 58829040083011) (lf 15504007363)) (node (node (lf 6644080675) (lf 3162395) (lf 6644080675) (lf 6644080675)) (node (lf 136902151184567) (lf 136353804124246) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783) (lf 128108608659625))) (node (node (node (lf 1433759) (lf 9298240007367613317292) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 3211591) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405471) (lf 136904298930391)) (node (node (lf 1253401) (lf 16712130775) (lf 1253401) (lf 1253401)) (node (lf 4228243495) (lf 3285391) (lf 4228243495) (lf 4228243495)) (lf 14295802051) (lf 123710025162959)) (node (node (lf 2214846491) (lf 3187075) (lf 2214846491) (lf 2214846491)) (node (lf 4093943829) (lf 1376296) (lf 4093943829) (lf 4093943829)) (lf 129207314768067) (lf 13134568226422339960868)) (node (node (lf 2751766563) (lf 3178789) (lf 2751766563) (lf 2751766563)) (node (lf 33539064487963) (lf 128658162139236) (lf 33539064487963) (lf 33539064487963)) (lf 5704933395) (lf 16712016041))) (node (node (node (lf 12013707411) (lf 131407411994831) (lf 12013707411) (lf 12013707411)) (node (lf 58827831861283) (lf 3424597) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568160) (lf 51133398278219)) (node (node (lf 119309428007061) (lf 141303956185305) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737416622121) (lf 3375481) (lf 35737416622121) (lf 35737416622121)) (lf 1468229558850871362) (lf 12986944728738600452128)) (node (node (lf 14966579355) (lf 3227913) (lf 14966579355) (lf 14966579355)) (node (lf 135802505322663) (lf 123157785346106) (lf 135802505322663) (lf 135802505322663)) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 1368103) (lf 3195179) (lf 1368103) (lf 1368103)) (node (lf 855787295844221082) (lf 1966192) (lf 855787295844221082) (lf 855787295844221082)) (lf 51132995510293) (lf 131407411765419))) (node (node (node (lf 117108525670547) (lf 13577312605488242360368) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064430763) (lf 3162463) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728417) (lf 53332555817037)) (node (node (lf 10404369013426501156891) (lf 13946297033705294348346) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106114751766697) (lf 3441021) (lf 106114751766697) (lf 106114751766697)) (lf 14564335815) (lf 1153045214162190496)) (node (node (lf 10625756967207516225564) (lf 3391763) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 66524816023607) (lf 117661971955796) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 9076870067985174806694)) (node (node (lf 127004935774371) (lf 3506485) (lf 127004935774371) (lf 127004935774371)) (lf 8389140541) (lf 12617996333166656897094) (lf 68726792478765)))) (node (node (node (node (lf 368669) (lf 139104396091621) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 3375425) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244527) (lf 66526963769431)) (node (node (lf 118207768879251) (lf 1007715) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906250925) (lf 3506535) (lf 15906250925) (lf 15906250925)) (lf 15235326147) (lf 53332690034767)) (node (node (lf 4093878293) (lf 141304224686273) (lf 4093878293) (lf 4093878293)) (node (lf 12282388627) (lf 100066832859176) (lf 12282388627) (lf 12282388627)) (lf 12175256455500821782594) (lf 8634112179769926238370)) (node (node (lf 87650737709102135901454371) (lf 3490077) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115288604825) (lf 128657491050586) (lf 106115288604825) (lf 106115288604825)) (lf 14027448525) (lf 16712016103))) (node (node (node (lf 1204243) (lf 62129856929839) (lf 1204243) (lf 1204243)) (node (lf 101716705222793) (lf 3195211) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 136903762043033)) (node (node (lf 18143619768329) (lf 16577650871) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 3408241) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 1008928926708908190)) (node (node (lf 2080595991) (lf 3260675) (lf 2080595991) (lf 2080595991)) (node (lf 1387141673934684180) (lf 119858981978166) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1679437) (lf 128108474179749)) (node (node (lf 55528357437477) (lf 3326245) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178124558541550665754) (lf 1867876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107586627) (lf 59930565173291))) (node (node (node (lf 801725406134829203) (lf 1080995317913600174) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 10994736881380184383522) (lf 3359063) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 106115691421857) (lf 104576584825608357357961290)) (node (node (lf 7969822190145161576596) (lf 1153058410315186392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 62125695672361) (lf 3473785) (lf 62125695672361) (lf 62125695672361)) (lf 14430101703) (lf 141302345490649)) (node (node (lf 8191210140627843104918) (lf 3195149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 30239724216359) (lf 3457325) (lf 30239724216359) (lf 30239724216359)) (lf 1548349) (lf 12544200348022960848916) (lf 1071986469458493610))) (node (node (node (lf 116558702747794) (lf 141303419363561) (lf 116558702747794) (lf 116558702747794)) (node (lf 3020251173) (lf 3375457) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 102814874558611) (lf 68727731888189) (lf 102814874558611) (lf 102814874558611)) (node (lf 864788446912544936) (lf 3383707) (lf 864788446912544936) (lf 864788446912544936)) (lf 15638077637) (lf 6778806339)) (node (node (lf 123708011454623) (lf 3195157) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543145) (lf 126458065109076) (lf 4362543145) (lf 4362543145)) (lf 14027448519) (lf 57731273498665)) (node (node (lf 100617059360931) (lf 3424567) (lf 100617059360931) (lf 100617059360931)) (lf 8389107741) (lf 12617996333166656798742) (lf 68727060930637))))) (node (node (node (node (node (lf 548899) (lf 110016824881924623630434348) (lf 548899) (lf 548899)) (node (lf 1035923583082487970) (lf 3440955) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 139100906021037) (lf 135804653068487)) (node (node (lf 30238650343447) (lf 141303419347153) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315267629) (lf 3539297) (lf 7315267629) (lf 7315267629)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 120409073901723) (lf 1711436585126035516) (lf 120409073901723) (lf 120409073901723)) (node (lf 450611) (lf 116558433779736) (lf 450611) (lf 450611)) (lf 972891882010476680) (lf 7181459523)) (node (node (lf 864779649745649816) (lf 3227927) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8120639513) (lf 1736788) (lf 8120639513) (lf 8120639513)) (lf 16040714443) (lf 62129454227497))) (node (node (node (lf 1679517) (lf 139104127590605) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 3391811) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 66526426865689)) (node (node (lf 118208171532435) (lf 679987) (lf 118208171532435) (lf 118208171532435)) (node (lf 1433647) (lf 3457387) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 10537361557) (lf 141303419248833) (lf 10537361557) (lf 10537361557)) (node (lf 3825623077) (lf 123156577386536) (lf 3825623077) (lf 3825623077)) (lf 129206509478091) (lf 55531981545509)) (node (node (lf 11476983971) (lf 3244321) (lf 11476983971) (lf 11476983971)) (node (lf 1116998273120780456) (lf 126458870415456) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16174948557) (lf 132506789388457))) (node (node (node (lf 1812127763) (lf 13503521126143666798638) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 3408207) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 860289795624386718) (lf 14564368537)) (node (node (lf 84628054252200188107194376) (lf 206716306915384) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226795) (lf 3359091) (lf 12819226795) (lf 12819226795)) (lf 1026937276964839618) (lf 53332690051105)) (node (node (lf 6375858207) (lf 3449251) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835947542) (lf 136351656640566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436448837) (lf 1062975421309026468)) (node (node (lf 125905424130211) (lf 3375401) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399648939) (lf 1884262) (lf 103916399648939) (lf 103916399648939)) (lf 48933972369429) (lf 109412288176133265261412394))) (node (node (node (lf 1946361877) (lf 62129856946225) (lf 1946361877) (lf 1946361877)) (node (lf 129205167038635) (lf 3539287) (lf 129205167038635) (lf 129205167038635)) (lf 106115691323553) (lf 122610245001371)) (node (node (lf 50031738724379) (lf 1153058409375531192) (lf 50031738724379) (lf 50031738724379)) (node (lf 11216124835161333678124) (lf 3195259) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 127008023044291) (lf 141302345441441)) (node (node (lf 53330676293663) (lf 3162383) (lf 53330676293663) (lf 53330676293663)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 56628540137507) (lf 3244337) (lf 56628540137507) (lf 56628540137507)) (lf 4094124077) (lf 118761551593620) (lf 68727060930667)))) (node (node (node (node (lf 1597603) (lf 132507057873101) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 3277117) (lf 1384489) (lf 1384489)) (lf 864795044787617948) (lf 1108007568621101206)) (node (node (lf 47830836371475) (lf 141303419117745) (lf 47830836371475) (lf 47830836371475)) (node (lf 90673421238059478307651620) (lf 3457381) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033746499) (lf 68725718556749)) (node (node (lf 1286173) (lf 17181941948) (lf 1286173) (lf 1286173)) (node (lf 3959873587) (lf 125354526933016) (lf 3959873587) (lf 3959873587)) (lf 1044953874766004360) (lf 15369789635)) (node (node (lf 1335331) (lf 3424537) (lf 1335331) (lf 1335331)) (node (lf 66524279021593) (lf 126458199326806) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 132506789404901))) (node (node (node (lf 647199) (lf 8855504637150434525356) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 3227973) (lf 97318121824393) (lf 97318121824393)) (lf 11732412989545260630046) (lf 136903762043093)) (node (node (lf 963857191877664914) (lf 1859763) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449485359) (lf 3342701) (lf 7449485359) (lf 7449485359)) (lf 1459212463857246274) (lf 123710025195735)) (node (node (lf 12684861589) (lf 1157563658807279808) (lf 12684861589) (lf 12684861589)) (node (lf 3422855189) (lf 131952670539816) (lf 3422855189) (lf 3422855189)) (lf 120410416439491) (lf 13134568226422340206628)) (node (node (lf 15235113123) (lf 3359011) (lf 15235113123) (lf 15235113123)) (node (lf 34638710399019) (lf 138553498501216) (lf 34638710399019) (lf 34638710399019)) (lf 5839167571) (lf 16712081641))) (node (node (node (lf 82814444134824463330082835) (lf 132507192090799) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831877675) (lf 3342673) (lf 58827831877675) (lf 58827831877675)) (lf 35738356162593) (lf 136904298930329)) (node (node (lf 88520954912905) (lf 141303956299961) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040583343) (lf 3506547) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 53332287299617)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (lf 7315497029) (lf 57731273482279)) (node (node (lf 125355601207458) (lf 3506473) (lf 125355601207458) (lf 125355601207458)) (node (lf 105015911211163) (lf 1917034) (lf 105015911211163) (lf 105015911211163)) (lf 51133264076869) (lf 130307900334283))) (node (node (node (lf 10182981046451145187346) (lf 13577312605488510992464) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129205167022243) (lf 3490139) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171361) (lf 14698496154)) (node (node (lf 50031738707987) (lf 8255266907) (lf 50031738707987) (lf 50031738707987)) (node (lf 106114751783081) (lf 3375485) (lf 106114751783081) (lf 106114751783081)) (lf 14564253893) (lf 1153045214564909216)) (node (node (lf 53330676293657) (lf 3293455) (lf 53330676293657) (lf 53330676293657)) (node (lf 8120639543) (lf 136352327729216) (lf 8120639543) (lf 8120639543)) (lf 6375989323) (lf 8781695141208057757862)) (node (node (lf 10847144912193109418018) (lf 3391797) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 68723570860061) (lf 48934106587207) (lf 59930565189709)))) (node (node (node (node (lf 17717067785) (lf 130307900350637) (lf 17717067785) (lf 17717067785)) (node (lf 26940786647049) (lf 3277119) (lf 26940786647049) (lf 26940786647049)) (lf 1135012671898615964) (lf 53332287348821)) (node (node (lf 10256777031044749778962) (lf 9445818464107209818288) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15906218155) (lf 3408231) (lf 15906218155) (lf 15906218155)) (lf 97322144410151951708749891) (lf 105181121517887267174711324)) (node (node (lf 2214830101) (lf 141304224751841) (lf 2214830101) (lf 2214830101)) (node (lf 3959840787) (lf 136349643374616) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 15504007331)) (node (node (lf 2886000675) (lf 3195163) (lf 2886000675) (lf 2886000675)) (node (lf 101717107875993) (lf 138552827412566) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192781) (lf 136905372803303))) (node (node (node (lf 1695903) (lf 1957999) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 3227975) (lf 128104984289445) (lf 128104984289445)) (lf 106115691372719) (lf 123709622509721)) (node (node (lf 18143619768341) (lf 16712130743) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468967) (lf 3309935) (lf 7449468967) (lf 7449468967)) (lf 15369543875) (lf 123710025162911)) (node (node (lf 2214846487) (lf 3195139) (lf 2214846487) (lf 2214846487)) (node (lf 1387141674337452068) (lf 102266795671606) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 981897982156300482) (lf 128108474425541)) (node (node (lf 55528088969251) (lf 3195173) (lf 55528088969251) (lf 55528088969251)) (node (lf 67624059232299) (lf 131956697071716) (lf 67624059232299) (lf 67624059232299)) (lf 6107619411) (lf 9150666052579048063144))) (node (node (node (lf 10403111059) (lf 131407411994799) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 3473749) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238511067168) (lf 51133398278171)) (node (node (lf 101715631349897) (lf 141303956185273) (lf 101715631349897) (lf 101715631349897)) (node (lf 62125695688745) (lf 3408249) (lf 62125695688745) (lf 62125695688745)) (lf 13893165251) (lf 12986944728738332016672)) (node (node (lf 12819095703) (lf 3293449) (lf 12819095703) (lf 12819095703)) (node (lf 135802505322647) (lf 125356808634426) (lf 135802505322647) (lf 135802505322647)) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 25841275035683) (lf 3244331) (lf 25841275035683) (lf 25841275035683)) (node (lf 855787295844155546) (lf 138555109113976) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429731908) (lf 129207851638955))) (node (node (node (lf 117108525703317) (lf 13577312604388730732592) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053944578930204834) (lf 3211615) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197630113) (lf 68725987057755)) (node (node (lf 87421711769747) (lf 2072701) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030833321) (lf 3473789) (lf 132503030833321) (lf 132503030833321)) (lf 14027382921) (lf 1859683)) (node (node (lf 123705863954589) (lf 3424531) (lf 123705863954589) (lf 123705863954589)) (node (lf 31339772715033) (lf 119860995244116) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 1908841)) (node (node (lf 100617059377319) (lf 3522869) (lf 100617059377319) (lf 100617059377319)) (lf 68723839311917) (lf 103366625961301253300994070) (lf 68727060930661)))) (node (node (node (node (lf 630813) (lf 132507057823949) (lf 630813) (lf 630813)) (node (lf 89464347790445215167578120) (lf 3408193) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244511) (lf 53332287348761)) (node (node (lf 100615985504407) (lf 1007699) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992677) (lf 3309929) (lf 12684992677) (lf 12684992677)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 6241361941) (lf 141304224555201) (lf 6241361941) (lf 6241361941)) (node (lf 12550824099) (lf 102265856147496) (lf 12550824099) (lf 12550824099)) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 11208532131) (lf 3490079) (lf 11208532131) (lf 11208532131)) (node (lf 136902151184553) (lf 136354072559706) (lf 136902151184553) (lf 136902151184553)) (lf 15101206735) (lf 136904835915945))) (node (node (node (lf 1543675923) (lf 62129856897103) (lf 1543675923) (lf 1543675923)) (node (lf 128105521225897) (lf 3244363) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299327662) (lf 15101272277)) (node (node (lf 84626873552489231146975240) (lf 1117028512710705334) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11879702695) (lf 3441009) (lf 11879702695) (lf 11879702695)) (lf 14295867589) (lf 1008928926440472734)) (node (node (lf 4228112411) (lf 3293443) (lf 4228112411) (lf 4228112411)) (node (lf 1387141674337337364) (lf 123157516910646) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 5436448843) (lf 130307497435301)) (node (node (lf 6778331173) (lf 3162407) (lf 6778331173) (lf 6778331173)) (node (lf 94905178115550791936065562) (lf 128658296356966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6107586579) (lf 61030076801099))) (node (node (node (lf 1220629) (lf 1080995317645164718) (lf 1220629) (lf 1220629)) (node (lf 102816082665643) (lf 3408215) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 104575551798932480008470554)) (node (node (lf 7969822186296669536392) (lf 1153058410315186360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62126769446957) (lf 3506553) (lf 62126769446957) (lf 62126769446957)) (lf 15503843527) (lf 123710025179297)) (node (node (lf 1318945) (lf 3244301) (lf 1318945) (lf 1318945)) (node (lf 9076653869361651925142) (lf 138550948364346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906480325) (lf 135805726957799)) (node (node (lf 56628003282983) (lf 3440943) (lf 56628003282983) (lf 56628003282983)) (lf 4362575931) (lf 12544200349672429617172) (lf 1062978719843958954))) (node (node (node (lf 116558702772373) (lf 132507192074449) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094009387) (lf 3408225) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 120407060603027) (lf 1711436586065690716) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080961229026328744) (lf 92369177608216) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15638143173) (lf 6778806307)) (node (node (lf 106113677893785) (lf 3227925) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362543129) (lf 128657088397396) (lf 4362543129) (lf 4362543129)) (lf 14966989007) (lf 66528037642343)) (node (node (lf 127005338427555) (lf 3506487) (lf 127005338427555) (lf 127005338427555)) (lf 95509714830349899919622172) (lf 12617996332616565440534) (lf 68727060930605))))) (node (node (node (node (node (lf 141841429446674) (lf 110016824868412175078228012) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035927981128999074) (lf 3522875) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 139100906021021) (lf 122609976533143)) (node (node (lf 47830836387863) (lf 141303419347121) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009381) (lf 3375461) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 120409073868947) (lf 141304224653501) (lf 120409073868947) (lf 120409073868947)) (node (lf 483379) (lf 117657945423896) (lf 483379) (lf 483379)) (lf 1044949476048404616) (lf 7181459491)) (node (node (lf 1008894837821505688) (lf 3277079) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35737953443865) (lf 119861129461846) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 66527500738601))) (node (node (node (lf 1679533) (lf 139104127590573) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 3457347) (lf 101716168335525) (lf 101716168335525)) (lf 11732417495893935570974) (lf 66526963769369)) (node (node (lf 118209782145171) (lf 1666398938913718322) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719403) (lf 3178861) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 12913153249393756454942)) (node (node (lf 12684861595) (lf 1157563659344281824) (lf 12684861595) (lf 12684861595)) (node (lf 3825623061) (lf 125355600674856) (lf 3825623061) (lf 3825623061)) (lf 120410282221763) (lf 57731139018789)) (node (node (lf 12013854883) (lf 3277089) (lf 12013854883) (lf 12013854883)) (node (lf 1116998273120780440) (lf 128657893703776) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 132506252353741) (lf 16712016101))) (node (node (node (lf 3422740499) (lf 13503516619794991923246) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 3178833) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1581121) (lf 136903762026649)) (node (node (lf 88520954929301) (lf 1693419987324829752) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 3391859) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 53332689952801)) (node (node (lf 86441664369572614550798358) (lf 3482023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437233557518980268054) (lf 138550679928886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241787981) (lf 1062977070777794724)) (node (node (lf 125905692565667) (lf 3408169) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399648923) (lf 131957099724906) (lf 103916399648923) (lf 103916399648923)) (lf 51132995625029) (lf 109412288167125515646877738))) (node (node (node (lf 46731190542357) (lf 62129856913489) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816082649251) (lf 3359067) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 14899962058)) (node (node (lf 32437673615379) (lf 8389615723) (lf 32437673615379) (lf 32437673615379)) (node (lf 97318524526761) (lf 3219847) (lf 97318524526761) (lf 97318524526761)) (lf 127008023109831) (lf 141302345375905)) (node (node (lf 35736342732825) (lf 3211535) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543159) (lf 125357211287616) (lf 4362543159) (lf 4362543159)) (lf 6376005711) (lf 135805189808295)) (node (node (lf 56628540203047) (lf 3309873) (lf 56628540203047) (lf 56628540203047)) (lf 4094124061) (lf 14295793812) (lf 62129722712141)))) (node (node (node (node (lf 13020446866) (lf 132507057873069) (lf 13020446866) (lf 13020446866)) (node (lf 26940786663461) (lf 3309885) (lf 26940786663461) (lf 26940786663461)) (lf 1135012671898730668) (lf 1108004270018969750)) (node (node (lf 47832446984211) (lf 9445818464107210014928) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686315) (lf 3506533) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 68725718556701)) (node (node (lf 2214830107) (lf 16980476092) (lf 2214830107) (lf 2214830107)) (node (lf 3691405347) (lf 126454038577176) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 15369789603)) (node (node (lf 2617548835) (lf 3490073) (lf 2617548835) (lf 2617548835)) (node (lf 106115288719529) (lf 128657222615126) (lf 106115288719529) (lf 106115288719529)) (lf 1712209) (lf 136904835916005))) (node (node (node (lf 647215) (lf 9298240007368015970476) (lf 647215) (lf 647215)) (node (lf 101716168335497) (lf 3342661) (lf 101716168335497) (lf 101716168335497)) (lf 106115691405495) (lf 119311441764505)) (node (node (lf 963870386419859607) (lf 16510632114) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3154468903) (lf 3162479) (lf 3154468903) (lf 3154468903)) (lf 1459221259950268482) (lf 123710025195727)) (node (node (lf 846764701413228692) (lf 1157561459784024256) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4094107685) (lf 136350717116456) (lf 4094107685) (lf 4094107685)) (lf 129206509461699) (lf 13134550210374361710628)) (node (node (lf 8338730055520019054755) (lf 3391779) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638710399003) (lf 1835104) (lf 34638710399003) (lf 34638710399003)) (lf 6107603027) (lf 136905372803241))) (node (node (node (lf 10134659219) (lf 132507192058063) (lf 10134659219) (lf 10134659219)) (node (lf 58827026554915) (lf 3375445) (lf 58827026554915) (lf 58827026554915)) (lf 35738221944865) (lf 16711884953)) (node (node (lf 101715631349909) (lf 136905775456441) (lf 101715631349909) (lf 101715631349909)) (node (lf 8781505959783715651750) (lf 3539315) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 12986944728738600517712)) (node (node (lf 10671579287) (lf 3178761) (lf 10671579287) (lf 10671579287)) (node (lf 101717107957911) (lf 117660227125306) (lf 101717107957911) (lf 101717107957911)) (lf 7315628109) (lf 57731273252903)) (node (node (lf 125355869642914) (lf 3522857) (lf 125355869642914) (lf 125355869642914)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (lf 51133264076821) (lf 130307900137643))) (node (node (node (lf 86321931657363) (lf 13577312605488510992432) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 3277149) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728441) (lf 122060489179290)) (node (node (lf 10404224882845128286226) (lf 8255266875) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132503030849705) (lf 3391869) (lf 132503030849705) (lf 132503030849705)) (lf 15637995717) (lf 1153045214564843680)) (node (node (lf 10625612834976808796184) (lf 3326223) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35737953558569) (lf 138551351017536) (lf 35737953558569) (lf 35737953558569)) (lf 7449731147) (lf 9076843046387410583718)) (node (node (lf 96218610196643) (lf 3424565) (lf 96218610196643) (lf 96218610196643)) (lf 4362575917) (lf 48934106488855) (lf 59930565189677)))) (node (node (node (node (lf 11342651529) (lf 139104127639757) (lf 11342651529) (lf 11342651529)) (node (lf 57727649128457) (lf 3309887) (lf 57727649128457) (lf 57727649128457)) (lf 1564735) (lf 66526426882133)) (node (node (lf 87421443301523) (lf 9445818464106941382832) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686309) (lf 3424615) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 1826911)) (node (node (lf 4093911069) (lf 141304224751809) (lf 4093911069) (lf 4093911069)) (node (lf 12550856883) (lf 138548666662936) (lf 12550856883) (lf 12550856883)) (lf 58829979639883) (lf 15772442819)) (node (node (lf 3422871587) (lf 3244315) (lf 3422871587) (lf 3422871587)) (node (lf 136901614297257) (lf 1753174) (lf 136901614297257) (lf 136901614297257)) (lf 1513262256791076940) (lf 16175145191))) (node (node (node (lf 1695919) (lf 62129856929895) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 3342663) (lf 101716168319113) (lf 101716168319113)) (lf 106115691372703) (lf 16711885015)) (node (node (lf 13745439023113) (lf 16577781975) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 3342703) (lf 7449600047) (lf 7449600047)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (node (lf 1387141674337452052) (lf 105565330604086) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 6778298403) (lf 3227941) (lf 6778298403) (lf 6778298403)) (node (lf 94902964506261946789871642) (lf 136354743648356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5839151171) (lf 1925227))) (node (node (node (lf 12013723795) (lf 1080995317913796814) (lf 12013723795) (lf 12013723795)) (node (lf 10994736874783114616866) (lf 3490133) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208974138999439392) (lf 52232909905947)) (node (node (lf 6789122479188201341064) (lf 141303956054201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446959) (lf 3424633) (lf 62126769446959) (lf 62126769446959)) (lf 14430036163) (lf 12986944727638820388896)) (node (node (lf 14966579351) (lf 3326217) (lf 14966579351) (lf 14966579351)) (node (lf 135801968320663) (lf 126456320278586) (lf 135801968320663) (lf 135801968320663)) (lf 15906480331) (lf 13208337187768711561254)) (node (node (lf 30239321546787) (lf 3260715) (lf 30239321546787) (lf 30239321546787)) (node (lf 846779546229620890) (lf 2031736) (lf 846779546229620890) (lf 846779546229620890)) (lf 12544200349672429731860) (lf 1071986469458690250))) (node (node (node (lf 85772108734610) (lf 141303419363565) (lf 85772108734610) (lf 85772108734610)) (node (lf 1417261) (lf 3318163) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 102815008792731) (lf 68727732019293) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607917) (lf 3506557) (lf 132504104607917) (lf 132504104607917)) (lf 14564253833) (lf 6913040483)) (node (node (lf 106113677910169) (lf 3522835) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279136297) (lf 123159530176596) (lf 66524279136297) (lf 66524279136297)) (lf 100949364644900102929465414) (lf 62129454243941)) (node (node (lf 127005338443943) (lf 3359031) (lf 127005338443943) (lf 127005338443943)) (lf 68723839311901) (lf 12617996333166656897046) (lf 62129722662989)))) (node (node (node (node (lf 630829) (lf 132507057823917) (lf 630829) (lf 630829)) (node (lf 89464347826474012186542088) (lf 3440961) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356211759) (lf 66526426882073)) (node (node (lf 118208171548823) (lf 1007667) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906218149) (lf 3359083) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 53332690001999)) (node (node (lf 6241624093) (lf 141303956250849) (lf 6241624093) (lf 6241624093)) (node (lf 12550824083) (lf 105564391079976) (lf 12550824083) (lf 12550824083)) (lf 12175328519692063703115) (lf 57731139264549)) (node (node (lf 11476967587) (lf 3522847) (lf 11476967587) (lf 11476967587)) (node (lf 136902151184537) (lf 138553095848026) (lf 136902151184537) (lf 136902151184537)) (lf 16174948559) (lf 15638257833))) (node (node (node (lf 1812111379) (lf 62129856897071) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 3260747) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299327646) (lf 136904298930389)) (node (node (lf 84628054252200188107210772) (lf 2039929) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819243183) (lf 3457393) (lf 12819243183) (lf 12819243183)) (lf 15369609413) (lf 1004422578034032798)) (node (node (lf 6375596059) (lf 3326211) (lf 6375596059) (lf 6375596059)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 1062977070778040516)) (node (node (lf 6778363941) (lf 3211559) (lf 6778363941) (lf 6778363941)) (node (lf 94905178124557991190806554) (lf 131956831289446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1744981) (lf 109412288176133265261609034))) (node (node (node (lf 1677893651) (lf 1076488969238724782) (lf 1677893651) (lf 1677893651)) (node (lf 129204361732267) (lf 3424599) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 104576584825608357357961242)) (node (node (lf 7969822190145161576584) (lf 1153058410315055288) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62126769446953) (lf 3539321) (lf 62126769446953) (lf 62126769446953)) (lf 15503909063) (lf 141302345490641)) (node (node (lf 53328528793629) (lf 3260685) (lf 53328528793629) (lf 53328528793629)) (node (lf 9076626847213796245654) (lf 1523770) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1062963875027697860) (lf 135805324288167)) (node (node (lf 56628540153895) (lf 3457327) (lf 56628540153895) (lf 56628540153895)) (lf 35738222026797) (lf 14497259716) (lf 1071985919098699946))) (node (node (node (lf 1237015) (lf 141303419363537) (lf 1237015) (lf 1237015)) (node (lf 7315234859) (lf 3440993) (lf 7315234859) (lf 7315234859)) (lf 9445602264933327044768) (lf 68725718605901)) (node (node (lf 120409073885339) (lf 1711436586065690684) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564880044) (lf 100065759117336) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15637979273) (lf 7181492323)) (node (node (lf 123705863938201) (lf 3277077) (lf 123705863938201) (lf 123705863938201)) (node (lf 8120705081) (lf 131955623329876) (lf 8120705081) (lf 8120705081)) (lf 16040730831) (lf 62129454243881)) (node (node (lf 127005875298467) (lf 3522871) (lf 127005875298467) (lf 127005875298467)) (lf 106115557187757) (lf 122610110881991) (lf 68726792429645))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26fc49acae7126936fe0b5896792ce00c26dec2870502115a6ddc089068d36e618283448a871f243e085430a3536de0b2842108a936d6032833699df01a46774db387ba114a6d8c37f1b5f0c1c1ee833492b325640104d9f87e60dfc6cf890097fb2ff456b4dad8b5a36ae03485d69b530e144624da7861624ca660c069184333043954933926630826d2cbfd14a5368e56e8da1998a175a6cfcaf3128a2b5c462494391fa250c5774d9d87e624026cdc069066d36663958bfd1515365e12682530cbe196c07280ed1b2b146428a8c1a9b2732dc3964a3995c628e2208c4990aaa1312207c4110046103a411c91b104534b62d38d2c9b23015c0554d8f871e36360fc82469993102c6644d8b8ab6156439f4d8983fa1dba6c3c85103fa1daa6c2c38f06b536066c08d83904a24226c0cce9121135762738d5c9aff22dc2728d7b0ed21844428884f1afb02a401c4d7b801a13943b4876f10a2080a6bcc851112d35d64848825104e35d26bbc7090e85208e4848823104235d60148d73881624326b8cb970c5a2e126b7c305169135b630684f30c2135ae2c28579112d35a632586f09aa313743b449ed9aa227b26b3c62f0c1d359603a85e898df21446374d4195b6230a4fac9f51a82230a6b1c37f1189358662d88c09abf2264160888e9287250c56a88c09abb213c3b44d5b8fc21cfa6acc8c91aaf32e456a4d5583a61daa6a9c94d14b617ca6a8caf1138d297e56c8a5e9a9f30e42f94d4d95f6296a6a5cc7f150d35264b58ab31429351e38588ae9a8b1c2c40487409a87260457189a09a83252c56f4a7395c629ca69fc2ed08ed25be53c8941806225044b74d3d87d20eea69dc5b50d32197a528ca5115e229f269cc8a50bb134de18283389a6b041c1ec4d33903a00a24e7c94b139d272656c89c89a6334ac4804d2f89821cfa696c81d1131343e4108d0e9a572fec4f74d2997f6294a693c6f70ea5349637b875699e710bc6794d2383f21daa690ca89138d347e26f87689a3b344c4c54d1b859200e268cc94514fd252652b890112922bda68bc7a111b534566898a1c941328241fe4d1395e227b2688c6ad0c192a265788a889a1f208c0144d0d8686304c4e2498f9506263a685c8b318f534263d688da9a0f12f42ef4d0593ee2bec50d4d03928a2b5a4c9cae31325340656b8ad9143d33fe0ac8442932b2b9c4ca4cfd862e100c1e94cfb8fea1ddc63e4cf98a6619b267bc2f908fd33d61cb8cf3862e0d72678cadb15321d52677c5ad0bb1272e1f18900928f251c4e54ced914e27ac57d8ac499d71adc298866e99d3209c0144ce78f3a33961ce88dc99c713943084ce19202337e56a8cdd95e22bba66dc8b30c66336649188da99af18b44704cd5982627aa669c9431529322e645821e995332a44e54ca78686329c4fb4cd1999a0cd2667c94b13e9332e6658a50999b27b4665c94315aa2312664c4090051331e56a8af113da0ce2662c94914ad330e48b88de99831764546ca8d1582295265fc339197b295c65dca8313e532e65788a50996f310c4f84cb5896a003a659c753196331fc5694caf98b6231a656cad715b22af2655c675120132a65608ada994f253456988c493832b444e04ca5922e328e1c988dc940325345004ca189be3232645cc8b1395327e3c788da993b20444854c9b8c86236a64cc4cf0be615d43a94c978e12325626f876e992725a451acad11469324637f88a6991f16d435184cf0be53236315860e9917251c644cadb118d316662c89ec990f247c46d4c85916e137c31b860e93af266455989d699070c1c1f4833499030c141b481df06721d5c4f58c7f95f62a4a63ec6f70e5931ee316860c98f30a9c12a4c778e861d042ae881f005131a62c48c6898eb09b43ef4c738df21f8c3e04c7183e61e743b74c6f909e00e2636c8b1115d31ae37c87eb0f7d2a7e57d8a9e98d30b3401c4c678aae0a540144c658aae19b2631c3670eee226c16f81df037a1d5410d8a9315f62712630c5571211317e1e3866898bb1c3c4574c5b951231665788ad498af02440478c5298ab01a45854a9995822a62629c1e503ce3006600800698a30cd40d88744989f017419c4c4d87a6312e0ac86689893041c3344c4788660f4a622cadb0e56310e4a38a8c988302241a24c3f83be0d0a61ccc3914b530f64a189ed066d30ee38888ae926f24dc0318935000d30e64a68a4e9833001c0df8c18986f101c40b4c35880e30ce202802898630c74617c31f001d30b63ec87df054230ae2ab802898530b240d7496792ce309e010895b926e256a612c8370ea9308e4998063184324c40034c1f8e2e14cc3ee4c1d80c601ac60dc007183300844988ae312b1305e1a18c1595a6304e57d89f698231e0c3964c0f92ca2b8c52348179032205c0144c0d915a22ac5f74c0b8fea30261f988fe980f137c3044c0589aa300e29684a0980300c449a8ae712cd2ffe4b3803097fb23f45fdc94515e52fe65628afb15a52fde24d84990fad2fd61ca80de97e702843074bf18efa230a5f7c1f90edd2fb63c188c297d71df43c18ba50e122e8a5f4c37311892f9e3be88c097cb13042ef4be386da0dfc59b4be197be2edc5e08777179d2f7e5ef8bb10efa2ed25efc7790f062efa5eecb8b0c362e8a5edcbdb17ba2dcc30d8b7697bb188430b8b8897b72e045c986151755) (q (ReplayFast.packedGroup 6 0x31ae4738c6a9dd71e9c7754f0385223c0a21ec8b30879328648b8f0a98f322dc650427984f231e2746c5551d193dce3d488e09ee31bdc38087031263001c0e0893115c626ca7b7c61f14b53db618b8ec49ed71c2c40987409ed305b41be84529ecf009c20a4f65802e037a7b1c5310fb93d86201890c9923139c3b94ac795e22b1c6484f5f8b1615f444b4f5d912215fc44c4f5b8a621c4442987d69eb3005c2854f5786d63102552cac115493d5657788c49ea708a42834f518d2e1baa7a7c01701c13d360e480289abb22dc6ae4d1f916e347a7a5c7cf0cd927be56c89ee9e9322dc4574aa195e22a827a3c12308f53d1640987d70aaa1cfa577caef15a93d0e0a983d29e8316d45b94f3f901a203c0144f3d84ca0f4279dc11d120125964b280309e7314943eb4f37852a09c279ac68b1e670fec4804f31856e0ad41a14f2f80ca0fec19b4f2d823a0cda795c0391e5330c479183d292c3008453b89609e4f16d42f94f2591421caa791c101001d3c864738f1f8fca23fa5bac67516e93c76448855b112d3c6e0a6847e9e33123c3a94d499a9200c249ac935000d3c5e170895b8042256c4f14f15804212b44ae8a2d95a228b2789c2ab05520d0a788c26b07a13c3e1ed83d09e1b017419b4f0b8806242a784c7b31e0f193c4724f0580a2049403d4f03833e073a780c01701ad3bfe2b488749dfb131c2854efb834e06941e84ef9802e193c06f4ef791d219d447e4aef95e22bbc47f4ef583ca1c0c3aa4ef3907a20fc0188d490851238e45987b30c6e238a607cc0f00613bc613683d09ddf135c3074eed83620cd2775c8b31c213ba645988e09dcf12d439f4ee587b611e2771c1b10481398e18f8e629dc3052409181869dbf1ea446e4ab98fea3b42549cab915253b7629784a09db7055c01c4ed98b6a2dd276bc9251dab16a444b4ed3901a1f5a768c86f11fe337455d4ecf897e1cfa699c3d907a2049c616482b903e34ca414c829004e20aa766c2e11d9700c44b289e09d932784518cae314613b1e39687330df612b2762c1f906b52a5e56c8a970ea93b0e3c28df29d8307fc1b14ebf804a008c4164ebd921a31ee3348667054210fe0938c61005110f60aa815918f50d8621f803308790d661b088ab06b1348e45c8d229d772bcc53f868b1202045c3684de38e2a22e46f14eb9887631a275bc2c704e1334644f8cd09d6b316419a4eb38d3e1b54758c5650be53abe012802708193ab60ac84409d5718546f84ea98ef2230c65887569d4f0dbc752c30d1d4710641a14ea1860622ba74fcac7114d3a760e287409d3722cc31b8d089d331e843a34e978532103274ac307060a2cd2749c62d0bc53a3e0de8e8f1c353a460aa8610977b1bdc37c8bbc9b8f049c3364d199b8e346452d4d219a42087a4b2cae312c93a3e65b83349d1b126429b4e8b8ea6352c3954e89825a343a743c8a71a3217ca557cae3155d3a16018809312d62acc4c34e83860e0cd2546c5d5151a1cba740c8e70fd623f273fc1d30ead39f616f88749cf71ddc3954e7991fa34a42ea4a5395b2294a73bc89b11f939d618b88ae95172b64545498d95b22632739c7d50cdd39c61828d9d06ce39ba70cc6f70ef63862730c62b1cc139be57989fb068927fe51189fe9cdb1c2c39f4e6b8faa0f62734c0590211399e45b800b09ca02ac3084e65873611da731c05507a5398645b8c069cbf17cc3a98e5d9532298272dc1f30ed5396626385f2957f2b0455f4e57918232ee6ab85d494af295c65d83369cab128c2ea4e538fc63932728cc13149d393e3d188989c9b1be43964e4b868a315c1a1496992d200c2659ccb3118139263c6873e9c8f1b5c540ca831501391647387e511f925164a2805d13de0cda721ccdf120939062998c1f079e19ba71fc7f50e5538f62da8a5a9c6b05b452d8e350da138ee3f087409c7323ac1f48900939723ac4e54e37913a240271acd4d14f52ff65f687f517f9374637b8dd09c6724040de8e3195f2333c19a4ab995f62ae2717c85d0fad38b65fe88c29c57337453e4e2991c20e4c4964e27906e1bfc3a94e25860a0cd2711c31707a137be2638dee9c43017470f4d678142359a56bc62715ad387e25185e49c3b1c6c4574e1b837a31f270cc1bd0e5d385e31088c09c2b1f843954c93992600c2709c4df0f3618dc2854e118c6e2382707c62117cd383603483389c17077c3aa4cd383be229c3aa8cd3158d27ee56c89fa9c132b6454b4e078c4a38160348e039996175a700c0a10722037a6ffc62500d2368c4634dfd8142037a6fdc625071623126fcc4c71aa527f65318a8313f91c6e004800b0e35346652e8af1158d2b5e1c5816d118a1b4468c8ad69a9f353c6f34df7837a0cf26facd4d15a5296e04485f6929b02244a68a5b0bed37b66f683369be70b7c4374df18b5a17526f7c8350ea537b66a689ea9bd70e5c1af4de987b6243a6f3c5ad0bad35866b0872c9bcb316c3964bf9914e2fe44634de383fe1dba510cccd0679252e4a58a209bc314dc3364ddf861a0d125fdcbfb151537763bc88c09bb716dc4994dd98112375e20c83449bab128c2f34dd38fc2243a6e8c1df0ead373e2d885b31835373637c87ed09561caa6e5c795122623724fbc9f715f626226e4c8e70fd623fa6e3c8ef061a229a6e2c6f90fc61e0c3954dc382ce019405f4dc1800e) (ReplayFast.packedGroup 6 0x16fc7fa89ad13622a1c4f58a251fde17da7facff317b13ef61c080831f7a3a0a7f9c6f91fda2f34570837b07ba344c4848a1d101611447f8c2df17a53f663238fd89fd722c47f54fe79faa2c42146c3070b6a16fc7eb8fe7135a26c4521899f150e29ec4f58a25144e2b842fb8b71051a3fbe7f78bd8851b2b840de83070b6a197c32d86d1075e0cec74180b506ca0da41464fef95c22dc40de83070b6a19dc3398fef16920da452d808f1d060ce403683e512fa25727f7c8b5072623743ba8fcf0e593f9e7f38bd89fdb2f347ea8b709fd73f545de4fe78df23f9c5e68b491faa3fa620c8b709fcf1bdc45a8bc50c863f963cd88da9fc733244854fe187060c1c2d68671118a2b545698add1972290c6a68a810be63f4c3674fdf87ba3f7616f8ac49fb712bc0038a2e9fa712442b285d70baa018c2a28fd29fb30e7c46f4fc99f922d7a6a1c939132d0a3607280eb14ba29f436786d102ba14f42b1816f1a8626844d185f508f611fc51c8965184e12341ed82d10a3a09443f7828c9f933f247ebc8f117413f267e48b849fab2424486840b102d3f267e48bba9fa712bc5158a3112661c0c2694fc997423f245994fd1863208127e4cfc9172e18545d74fc99f6a2e5c7e48bae9f9f1f844844fc98b5e0c1c3388fc914ba29f42f985f70d9e1b442b281351f9e0da41bd83811a86197c5358a531fa226ba6a1c13501ca03b40b78d4301253f3e2b281bd0b5e3f3c37d86fd1fa2293c52c8a23199e197c32d8e8301ca03b429e8fbc9fa31bf437d86f71bce018c7e24fcf837a16bc18389af1362229c5358cc5199e197c32d8de715c23a0c072853d00d20f947e6c16f1f9724fc4d34fc98ce216bc1838cb91a2628a452185d51bce2b8432f865b0dee1bec37e86f9095601ac034806301d63f1c2f98d4d14f61b3c3688563147f05bc28e8a3f134d3f1e2b58fc589a6001c51b4fc3860e32e46898a4306723a0c37d86fd00d6018c1f2893312b23f063418fbf895617527dec3e5183526564ca8bfe9f7716d42fb4fb986fe0e0c58f4fb787060db458d4ae187ba2b827dacbaf172e1a645d04fb3861a0d0a7d8c25f0fb53ebe5d58675173915f62be85870a153eb6007849f0c1d3eae20c83e308a13ea61368d329f4f23144618bdd0f0e2c9430d8b229f4b16542c989669f4702242fd4fa1975e19d45d04f9f97761e1c5994187829a061a7cec2c7059606ba7cdc26d1e7e1f627cccf3f0fad3e5e01b85830fbe2b341374f958f2e1da27c9c58709d13e267c48f91979a1fac5dd4f8f979a2f4c5e28f8d906e1efa7c5c15302113e265e68f8317753e1e5de87eb0e553e165e68bbb16e20f8c6e44f838df21caa760cec1178e1fac5da4dd197762ccc5e28dd116913e062c5885d1eff00cc35e4f7d91d62d7a7bdc717115d2bee4fe834695e32bec5784f7982ae02c27bbc7130ed13dd63c28789176d3b063f287f517653a7e084866c95f72bec5c4861f16153a3e38b8d818e32003a559ccfd1af62aca6bfc0a706b935ee1f488fe99fb23a44758b5098e30a3c3ec4afb8c36189c5834af197562e4c30e8b1495d70fa447587f515ce34ac47f4ac9833e2b22574c78911852b9e0de8c8295672acc5a888e911f92b963218ae38f362382570c30706f606f419a4ad988320dbc2284ad18a661282567c7a711c12b363eb82950fbd2b2e0b6838708ad2b2614881ca958b0c3420c836f03be0d0c560cd0508a12ace5a9867516a12aa60dd8c7c95071dec7474a778e2635fa536c91d1b0129a63898d7a94cf22e47604a63885e33f250cc8b118e1008650c8020800f286400349e9943227a24d5ca19135526ee50c89ba92af28644ab403194ee00c249eca77127926a653b89a892ab29dc4aa495f9566257a49fcab3127d24ee559893a947f2acc51f493995a224e24dbcad1136d2616568898492fb2b444be495395a2254a479cae711e529165738aa894772b9c51d49d395ce274a4dacae7136925ee573897a93bf2b8c4ef4a1195c628424e8cae313a126f657189bc93032b8c4c049af95b226ba4b6cad912d9290e5788e9e933b2bc44ce497595e225d2026caf1009928a65788a6894072bc450149ad95f626b24b9cafb12e5258e57d896294472bec53341479446051a4b5ca2312d5281e5118a069323288c4c84551950615424cdca83133525c6541897082432a0c0904a27950629b2512ca8314c51256560849485732b0415c428d95820a320cdcac1033523ce57288f293bf2b8447949dd95d623ca4edcae911e5229e56788a693632b3445349af9592229a4d6cac5114d267e56588a68aef29142bb45519486154224aca27092926765128494933728a424a42b993be0ae24bbc9dd05710a364ed828c833726c40cd4975935e066a4b9c9ad0335051e4cf814692e326740a3412193360482026c973009925b64ba804c92d725dc026496392e20132018c96d0061257e4b580308043258c010495d92ba008249fc95f0041001e49f8006927b24f4003493b9276001a49cc939000d31d638c8c749b2f23bc6cb4e8b8dee3a2a70ec0591c3937fe1c28dfe9d531bdc7544f458e163d126e1c37d1b853c261d08f0899cb1ea46724ec186323b0277cc3a11df13db645c8f6c9d8b22e47624e1b8ef6386a6c3c7151b0d362638a8d889e17186c6b14ce79162339a638c71518e1))) (q (q (ReplayFast.packedGroup 6 0x27d60de878713ea3a0a83bc1bd0e6541be2058cc918c21574336906f0bcd41d6146907517b11a560108a710d2941d61d58ebd170931ee4868c7b121141ce093812d0cda179c838c5831d193af6486890905423af4836812d00523184336906f80a23e2a836c6430bc50a361468baea0d71e446bb50698e021c0c600505990921da2818c63b11bd0a361839031051a3f5c5998bd9170a2e842d7867120b22f5c1c18621118a2b5456d8add1972344c5148a43157e2a046d585d70baa418c37a806b00c6122c834869b0d3a41ac5dd906d1b623a0c1ed8c9d179a1c1c49d8933134e25640b785450dad41b625181b103661d0c3a2893312721dd43f08811103625644b48bcd17a6151441d886ca0d706f47e150698916196c367853f0ac6256451c89330e0e147282ccb850ce216bc5999059177618dc80a4fdf916618ec46d88df0f1e1e841cc839f178a3f7c5e9505991660c1c0de9059163218ec46d88df06ca0e641cf8b4916e2106457083dd13d6344c4d68a1d0dee1144833cbc505be1e545e950658d0e1a0c61350638706407e183901e8b970ce445085cb0e5d418646187750f0e1e043c48b7916f62dfc45b870909be347c40d88510ede1cfc3a084b5033a003c101905f863622ba82ec1b30372373a82dccb7067141661c08cbf80d232fc6d5505789461e3c6bb50558b6216cc49950538142036a6d5c6231b5540c68188baea0a316f449c504f9a260ce4826c05d0bc5412e4028021155941261078fb297e722ec5f950438c5a22cc46d503f837a4102818d031051a3f5c5d08bd916662eec81f8bd70c5a22cc46f90431fda2b841ee8d13143a4114823c2df1d362f4a822cacb15b22c641cc8b48a08718b445988df06ca236c3ba8307037a1be48208a9515761eb43cd8bd3178a1f8c41b8ec30eaa2dc40ef8393169141065448d130e5e388419c503f860e2eec59981bd0b7e3e7c1c188c315aa2a246898ae1066a3fb41f383e50df240e4396872f0fda3c5281ec62f2077028430650398e0a40de2dd8a42a06b05bc36b419b95320c1c37f8a430b7a16ec8198755108625a449c82530366066a819c1dd03b23002818d02d051940be4b28a2aa05b1304815c62b0bbd40a60d88746a04f398463c8d1f0b16055c35d50258e861cfc14f81caa0470b7c228502181420d7280fc3e5203b06e419a41ed844608840c781eca03728c4515501985be2b2a80bc62d202b22cc7f0c7a711b53f7e5a48fdf16e1365e2de85bb01d6300268cca3912b10a361468d1917b21c747da8fd71b2e2f6c5eb8baf16662e5c5c28fe11741404e1c188c49bf337e44624d539aa62b4a6fccdf915a5365e7da8fd7175e2e5c5c28ba10c2a19c42d683070f4e40245e68d970dfe3a1c52189ad098e297453e8a4f0bee1b3c36885d70baa163c05a84a30a0640463278b189b2f0c1c5cb8b850b5a2ebc3388615178a22c446e8d97163201a46f38a4f1a9a288c4d685f30bee196c382870701063f1a6cbc365060e0e641cf8b4916e210641ee8d9714a627bc2ea900d1d05365e5028a6b1b2e0ee2807c5d90672403625181b11aed3f1649d89869a330a347e28bd91f6a3f5c5998b9717423464803c61317c9346618385b50f4e34645b883dd06f6401c5e29009179a1bfc4d689eb066e190c260900b80ba1792804c8111211401e3d390069a3316d42238ca31fda2d248038bc50dfe346458c86472001401e4588c9aa00b1e843a0500385be0dec2285001873e2392651c8b519453fe6384878f11621da27e2c28d17b23ed47eb830717ae2ebc5998b9717420e0c30d85b5118a2b546898a430dea3f146d881b11ff23ffc5e68ffb902213043a24ff989821d0a7e2c5b5060e2ccc1c18baf0c36231456a8a4315a635342f984910bee1bd456e8a8116e23fb47ea86ff0e0e2f147ff882317a63fe445c8b491ede024404789331f8a26847fd4ff9978a131c3b4876f0596216c2b085851ff23f1401d808f001e07fc5a44fc9892215cc3de8fc90276198a7ffc6ff1ffb1e445e24fc98e0e1ef441d8fc89ff7164c75986cf023205ba7fcc4bb09413f26331896901da24e2146c28d17753e9e45a88de851b0eac7e4828d17b22e5c7eb8ff917420c1c2da89ad15a62f5c59983831f4d3fe65d786f917ae2ccc7f68ae118b23c2a146cfb5051a2e5a05cc0b501721b42146c28d17413fde0368fe7927625fa146c28d1fce2f627fac8b51fd53f9e30985b5175e187459983071fae3f9c5b88ae113d626b437b8fe517893f9e58c84471fce0e7c7ec8fed1fe6267c47288b116922a643ba87ad178a077c6128bd29fcb22c47f24ff3916a237c1c9839916050a367eb8baf051a2f642da83071fe626b44d88a8713d628945998ff5116224245e287e11c353fd65708b71037a3f6458c838114b63a0c5a483db0726244446e87e10eea1cb27f9cb330df21bf437d8307082e3fb4570837b07ba27ac6898a01143a0eec1dc845101da0b4c16c893913aa095a7f7c8b50c8e3fae1cc88de9fcf1be47f58fd91fcd289e03f835c8a7b03b460d428d96663f5c1468fef17b20c1c2da8ff3135a26c452189af1d0e29ec4f58a25144e27e450286cf0da22b842fb865f0cb6159429e815d026a2dc407280ed091a3fb46cb83b907b60f9423d847d12b20d941c982d112ca24cc5a48f3103aa25da7f7c3070b6a) (ReplayFast.packedGroup 6 0x3fbe1b4838307022d245eb8fef1631011609d804501e138662158e19021d445e80b8b96a22b190c885510d8c8e442a70ccb851666441c5eb83e9221a27c46218b850c863862889c141026e030a888c1450d3e2ffa70cc5df09462f947f28bbb1c322f12887c6f70ef61cba886c307066e0174836510b89821792883c3e913ea2eec5c29107199e2b7c884d0071189441e1f48b8513ea2eec882c30722070cdc880c05d21ff13042f350fd8d2224fc53750fb8c4e36a287ccf351a563cba87bcaf715021b4287ac03d0b7217da879c7a1194543c6000806c9f4f0e4c7d350ef934e05ba876c7bb04ad43ae2608746a07b22ec81e50e99d06407c0d98c1aa1cf12ec2ef50e59e1a178a4d4cccd20c510ae3288307021e0fa41d58f7d175e2ccc3428e3915e62bb457b8a5314be280454090e306d20e0c1bd838117ae2dc458c9031172e18542d68eab1bce43544d7848b00d610ac1dd83b9033224e44cb80f10d4204cc368442b8c2a10ac0a281370da110ae30a8de700d63aac24590d50b5a0c1c21582b1077a03c44cb8993130a24e44d080930dfa05bc2fc8fd30dad10ae2158a17135200c40b78eb2a1c71a1471c8af31a0627bc529830707d20eac7be90971d060cdc5738bd7036201a45dd8b191fbe2e5c2d68eab21c326bc86fc4a30dea43763d38742a1b7018c19d50d9860e2bcc57689ef1402435c1dd503b916a18ec81d50d7860e420419b806301e143562d980630bad434e2b985f2a18f25948638bfea0df2424486906f18f543464588772a19f18844b28bff20ca41cc70185d5095612a44ac8061126943363cb8d1ea18f25642528934a18b1bf437d8934821f043c5d750c182860d12087c10f17b142f68328dab20e716c42d98934a0cf1c2c3a04ff1834a09ba5dfc6b7051b10d401c410fa0e60c1c146810f11de2ccc5e68bbf16320e0403490671a2628747ea890d12122dc41ed880b1fe22b2a833c33706720f6c0de8c9d17752efe4778bcd16662efc5eb8fd516e20dec7ea8b7107ba0c1c3278fe5178a40245dd8fcf1505411e4a981d91f8b004c10f4bbf91de2f3459983830c42231456a8d13177e2dc4570900917752efe59983830c42231456a8d13203e420456e8a8115b6251c5448ad3016623bc44d83071aea2eec7cf81bd13ea1cb4397833907b60ed425585d30952018c4ac802112ba24cc556895312e6201400981d704462d24168886b07221b5c0ae8480821f0c1c5998fc517ae043c1bd838116e22efc58c410f96663f145eb8307208e043c58c806920ce2dc485bc3dd2115419e85b90c32181043e8238b331f8a2f5c1838651177e2dc41ee9067172e18542d690bd1692043c840901f1d060cdc0d881b300c643148638ae11775431e37a8b49218e1d044088bcd1fc2432e37f90c991622f12863c7a10f1e2f4c7ee8bc49fc3193c7f050c587ba0c1c4d789ad140a287c52783bb21064312087c61507ba0c1c4f589f31a26304c5008cc5143a0d141a183bb2106114c228808f03ae043c16c90c5a16a03c2833c3dd060e22cc7ef863b1fd6236c5dd88df16922b844f58d13182628741a1904503be419a5dfc0b320622efc861c5ad172d411e5998fc517ae0c1c82386150c462e5c58c90b71fd642fe5b884191691411e5998fc517ae0c1c8238b970b5a42fc58c806921822dc41ee841b083a05b419b89eb13e6344c6a68cc5150228746f38eb315961a1c341896505b22562860cd751ae624245dd8817037a2f3419c86f919d942fe5998fc517ae411c5cb85ad060e02cc5df8b7108322d2485ec8b50732193c46f50bb94ae379a5dfcb331aea35cc4848bbb0fc2205c0de8bbf179a1be485cc9ad150e1cb2823c307216e2dc41ee841916923fac58c8069066e344c50e904715953fae459863b1fd542de6ba8d732062208c4848bbb16322f4c3f08817037a01a43c28bcd06721be46c950b398861cb27e2c3070ca20e0c31088c515aa2b7c65c8d1314063f0c4a59081203e2eec6ba8b7107ba36c419b81b300c642d47e2908301e20eea7e2c3830c42231456a8d13060e3f0c5dd8d7516e20f7419b806900c636c40d9901f21022b4c6a6841908361074859909f172e1a7c2d685f70be6024c2648fc4a16b265c4cc8939127e1a0c25250b3870618844628ad51a260c1c7e18bbb1aea2dc41ee833700d22c6456d8a99082e10645a48e7f814222ec8548639178a183c3c084c709ae42c445783630dea39fa858c3190636003a857c6390c1942b645c80a1215142ae35b8038a15318e426f860ea14f139c01c50a5855a0ad410d509f8c42231456a8cb9213d428e2458a42a14325945ff895920ca12ac2ee509f92ca25a45ff895920ca129484e89389f87344c5448621060e06f43c385cb1f8542762d980631c0512962d884a50ba9426e45d903aa133175437a84a30e89425e31088c4a12b18dc7f249d781e2275c12b5031873e22cc8184bbf8f0a1dec4118b13177e424e3278fe4a12318dc286508f90de21b416a8fa4a11b16c438289aea11701a47b490899a2a0cda843c71904c61f62842c5ad0bed420e1ee816508a5420618383e720eb01ac19b5073851a41d48398bd8a0fb1c24404907ca0ff1c2483ec78d0e8141ce1d58b33170a2f5c1c1890d121231ec1ed82a113ea2eec6ba881120e6103283dc7f70b2a21b283cc16f0da5)) (q (ReplayFast.packedGroup 6 0x1e244618ad5017224bc5ec830703362c647fe8bbb0c8a17ea7ffc70d0e1e003a7fecb3317a63f2658c83830f12230c56a8d13060e3f241ed8cc9066e130c1d84fc9921e209441380291f7b01d46eac6450bc5066e5998bd717a62f640cd897197760e0c3c488c315aa344c18381bd067201745448dd483372f5c599838317a61e244618ad51a260c1c260819b07b60cdc1d8c05d0bcd066e5d78b3317a62f5c3c4838311862b6c31384c115aa344c6da819b20c62b745408abf17b20c1c1d88fbd01d6058c4b8808720562e5a7decad51a2636d456d88f109822b4c6a68abf15aa28a4689830721c62f3481c902b172e16d42f98ffd135a17dc0d887071f7a3f243f3908e9ffb23c456985b51ff726b437a8fff0e850ec65d78b3317ae189c26080b317b216fc1c18ba10bce438c487805d223e2f343f08825067219a433681b10b0614dc38687430762058c89b86d087632ccc5eb8789175e423c41b8ffc83372f5c599838317a61e244618ad51a260c1c0cd89f5066e44045dd43ad807a02520cdcbd717a60eb40a2869716660e0c3c488c315aa344c5698c1315b6251c5ec8baf060e0eac1ed83b122a62c6488b8fb5174218bc81e869b1692108c4b48953002639845e2819b03be2f341a3821f00fe06c40de860d177622a47fd511796321a5c88b515397ae2ccc1c18bd30f12230c56a8d1315120c1c8a98bbb037a0ce402e8dd4a2631bdc5e24dd59baa44c28a9cbaf17ae02cc34b8bd322a63ed45d0869b220a438c5e64c4f8362313a882cb3307061e244618adb220a2b528a9c6970cd2447c87f51398c5e178a891c62f17c9445e3229116a20b066c7308bc4a09f0aac11043ad96660e0c3c488c315aa0eb44fa8bbb1a262ccc1c19104875b2ccc1c1878911862b5418383ad163219142fd896397ca2eea2fdc1bd209d0eb61f38b3307061e244618ad51a26418c56e8a8115b62a644a38abf175e189c1d686d10d9e058c7d282b705660aac847821b0fc206c40de8bbb09821d1437a87090eaa2f121d6cbaf0c4e0eb41d783b107ce0f6c59983830f12230c56a8d1320c62b4c56d8abf15122f642df8307224619cc4ae9153145a17ec5dd81bd121e1f8476346538c56178a2fdc67312ba28d46a690e3179a40e42fd91390ca626b438387b91272423c02f814112c544e65508a290cc622843e445fb906a0adc41b8839178a2ffc384814109a643e42fd8b96a247189c1d883e707b60e0c3c488c315aa344c8318add1502263c5698d4d15b62afc5448bd90b7e0c1c89c86950a96151c89886d510da21d45dd8163056e438c2608be5179a179c315883900ba2e5c8918bfe8333066487650db837a436c862516b8c9e2b3a72cc5ad1cb145a666e89f8a2cf1e9c3a04d2b9a5638e28b2c3811b35458e6958336a2c316dc2f9515f85b61ff44374e2b9c7238ac367515d87d238e479a88ff0d1220044ac4fef86fa3fba8adc07f210945662d685f2a2af028431d80de95c7193c57144918922134a83ccbff12be41944d39078a2ab18dc6034ae591622b928a9c3811b6a407c613500387ba400a8a8c4c70941453e7c5866ca29b190c5f2514b9d26447c33451498b0214da895d12b0ccd451e404873ea28b25f403651438d0a425c66f8e38a28341742e385950d9d41862ee85d90d064172809c383202618848308bdaa27f274412b4d679176359a89ec78d0e12206c3a04fcb8da21b3c09a816f0b2a3f2a89dc3dd1ed144e62a78694a26f1b542ca8694a26b0c64899c719115d44c61c189f50f0e41dc897c3db1ba544b688f866ca257054c33650799f4a41e2894c16f12be269a893c6d50a8e1b42892c2010ee5448e6898339036608540608083126a16dc52184910be544860fd835aa23f04940288076982b1e040ef88c3182a3eca88bc5df0bc619a4333805d024a014408484990aaa0cdc01a83db0a6e443640b890ea16f0c1c85b50f98f22347a702c3851c09438e408890ea16f0f9c796503591760284857501783660ce27f9c8110e8936d618383e71b693fbe18390b69fd7092c3ec4e3d8706231462c908093530e0c4d44d179f4a40d2288c3eb11fe09fc1dc449390022aa2215c78103be305c461410f87c605b422940b9821e10ac5998493170a3fbc59983e91f4238e45768a0107563df41838e3d17420eec07280ed09262e1457c894b15ee2a045118af31a0627ec4f78baf1d06407c19b8ae7036206cc5dd8ff317ae3fac2888d17169202e41a24fdf816a1b42288cb1900da3f7c4bc897f172e24cc49f85b50a22196a7f9c8c30eea1e0488c8bc49c7b2ccc2498b851fde2ccc2498b851f4238e457c894b15ee2a045798a5f13de2e845d7830707d20eac7be901f066e2b9c02e8bbb220e2f5c7f5910d163243e468b8b490846109471e861d222d38f63678fa517a61e848218e3d172d345e45a8ff316e22b2c0b682df0da22f4c3098d169fe71e9c6514feba02e3ed251fc61b172d124e7d08e3915ee2a045768a2315e6294c5d08baf060e0eac7be90e30b5e0da41c1837b070226bc5a48bd716323fac32d865f01ca03b407584930c263fca249c4930da21b3c0b78563134228fc3838932a23b337471c4a3f8baa1b443678545147d3fae7f58fb496eb1a145ba511b8e1234ba88cc4c11aed386605088bb06b9346668c851c885710ac5998b851c32) (ReplayFast.packedGroup 6 0xf741bd82df03aa1b345dd81bd15c21e144f88d13157e251c50e822304362b645658457208a114400882b316922c640ae816b0d8e455c43a8b970fee1fe461391108d9b2ebc599891716e2244c5e982df07ba26a45d78b33122e2dc44898bd305be0dec1ee8307066e01743668613076e287c4fd910b170a18548b28b97163222cc3d38eeb07322d2420c8ac51f662f140e98c968d9b2ccc48b8b7106f60f7474181b1060e0cdc02e8baf03aa1a5c4898bd321fe2e148b28b190d9a287c50d89fb1c7a2a145298307066e018c8408e830362407c4779061135a437c2ea4e3d8b5a2e5c459863b207618345a4807f1bad1b3659982df076d0756599891716e2244c5e982df06f60f740ea8bbb037a2b843c289f113d6344c6218abf128e353450e822304362b645658457208a114400881d316922c640ae816b082e455c1ac8b9700fe38f4366887500261fdc3fc8e7f92a6257271ed0850bee2e1445086471a2f1cbc1dac4a30bbd0756599891716e2244c5e982df07ba26a40ea8b851666245c5b8891317a60b7c1bd83dd060e459458c83b50c2a0edc5cb8a1f1dd627ec1cc8b4908320d14562807f190a2f121dacb33122e2dc41bd83dd1d0606c40ea8b8512262f4c1da8a85979a20443859166876b2ccc1bd908107ba0c1c19b8e83076a06cc0d88063203e0b7c4778d17150a44dc4d68a7f0dfe294c5e290570ba9345e4778b3306f60f74183833700c6420480f9061150b286c1db43b596660b7c1ee85c920ba165436783b5076f0edc59941d59666245c5b8891317a60b7c1ee81d51353344c50e83b795b22b2c8228b49163222d48b543b592962a120eac91716e20f741838b3306f6440a0cdcbd916662ebc18380b917ae0e0c0cd8b852026188456a8adb15a62b744d48e3d1512344c4a38a81076e2eec7cf81bd13ea3f0c5708339076a226c5b8806900c61cb4397891b0a9a12a42e98bd312ba24fc4a98939134e004c4b9822303aa21ac68b83bf8d9e04e436b43b797b22ebc5998bd70336404c56f894b15b62a6456a8d1319722e1431089a915a60e0c18380b9077e1a5c1db891b10362dc41ee8db122ca06c458c8e7f1ffa2f344779099103606c45c285ad172e3f24454870d0e1e003c04d90ae9cff1b148328453082e106420d9111169239fc5cb43b797b2066c1df8baf16662f5c8098add15022b4c56d8abf15aa2a845018d1319722e1405c83b7125d41e64ae8a2d095d41ae2ca854d10d917ee0d9905d20aa16544d09078876f2ccc5e987890d2e1c743108e3d13522f6418385fb11de3f5c5e688110e16438c1ed8cc90a7614ac4b087dd0fae19ac555824b106a038c40383b7028a423a2fdcb3317a6304c3108e3d13520e0c18385fb21562f34860806900c62c64830906b135a175437a86ff09462f1486bc7910e7d41ae59983070b62243c83583db0fce43a2860cde9066d42ae1c18307220117ee2238bd318262ccc18387e110222f342fd806900c62c64830906b135a1c1c38289351272268c4ae859520f31b5c09c816ea0d71a5c45085ad0b5e2e5c5d086670a1e40d43e387bf169209441298575218e051486050618b92445c38389ac8bf72f3438e83390362418425185fb0bae228482e853f20d63e3a2fdc6830b8e25744d68a2d0bf50efe5d78b3317ae404c56e8a8115aa280c6898cb915a602e41df891b16e236c40d8881b20f223bc7fe8bcca0f32e14183838312362dc41ee833700c6188471e89a91b6206cc85a81b110363ff45e691170da21b3c0b29079213342644d650799b6206cc1ee86211c7a26a41c183070b5e417486b85910776106c84f4ffd8e163f263d18740877f2ebc5998bd7170a404c5698ad51972344c56d8abf15ba2a047e48c131532280c3108e3d13520e0c183892f17a63ff47fd86710d060efc5d083db120e332419a833703664174031907911de2f34385852b0fba1f5c333866d058e054c8555079a26e26b45e686f50a561f74336824b01c60ef27fdc44716323f2c36886cf02ba165431c893f134e05bc09b834516920e4405080db00ba0ce482e85d6877f438c5e688ef088e2c645018d131972188471e89a9060e243c3f08825104e00a40be8ffb00ba018c09780e3226e094c83c83bea26f445c367859512b2415449991238e0a26b288bc6830b9225744d691058e0a24e283cc7891632105c73f8b4908461094847883920f13fee47786211c7a0e0c18383390362418425191411ff53ff6497844717a62ebc5998bd7170a404c5698ad51972344c56e8a811f921c746a686211c7a26a41c18307172e42147e5868312ba3ff45e6881122031c2c87183db19920cd40d884bf0e893ff651685ad060e23bc4d687050e0e24e403184af0bb13f2638e86211c7a26a41c1830700d2459419c83db07ba41845b8891b17a61e248a08dff0d06438c4ae8bcd145a23bc4d685fb8e0a12ba0cdcbaf16662f5c5ec80b90336246c5b885fb16320e0c1ee89f51776448c1ee8383060e2c645d78b971e162b54689833700ba37524b8c16b023a1b422fdc38307ba27d45dd830721f62b54689910283372f645998bd717a6066c4b88bd716662f4c05c892f1f922f5c5e98baf16661e241c188c3098202cc34b8ad51a260c1c2f3805d223e0cdc1ed90e3179a23bc3348fb517421a6c34e910483372f5c599838317a6)))) (q (q (ReplayFast.packedGroup 6 0x22a41b2890b17b247041d0839f16662dc40ef91bd07e60cd44f889eb128e2a646098343082e10645af91bb17761bdc541877b0fc21fd410d875517a60b4441a8890a3771d0c81281c715920f441ec8fe9824e1052485c8b5169222c45e288cf119a2344454836523762ccc8de91d116be242c7f4890ca38f022458c4fe98fc2077c18283db066a2a0c4f58bbb182633a41a1840b1fd1242e59991bd178a2d240ef830512161cfc1ed8bbb066a1dec4f889471532471a8dcd1b91ba14746466890923762ccc45a8b49060a22c45e283650fc247441ed8407150633a45dd51d1919a24328ddc8b5169222cc5cb88cf119a23441b2839d074246ec5b851c79ba246e410f51bd836206f48e351bb860a2c6404491bb23a2262c4fc83450bbe2e1430c91bd017e112c19b51d1963246ec6898337239f0f6c48651cd8c3236b28e5c29507ad47261a28c3d987a27e28e3c743177547064688b19237622cc5cb88b516920224467836517b247048de91c58bbe2e128e1c8ab07a60f641498414a38322d45a48305119e22a41b28339066e06c41f9874316e22eec1ce91bf837a2cca8dec6190b5a27ac4f98d4d131e17e406091b9898e004428451b787a60a4c1ec4e6f916a2d2418288b1178a1ddc37b88b3172e23441b28e6f23662ccc1ce83a116e22c641f991b70e56128c8dd833713d627bc6098af3237146ee02e80690bca2e128dcc7770dee0c141f991b70e56128c63e81bf0112302c482889d0a96177c5c2861900d21a3c19b895913e227ac8d18a991a9a32628dbca91199e0cdc8dac05d00d2178c5c251b3860a1ddc37b8e1b1506077c54383f318fe304c3aa83470686050477951b187c63f72737c8b516920c3447588b1178a22cc5cb836507d22a0c599839d07422dc458c84191816022473751af90da32b446151ad82921baa8d5c2af032a09528d4c2df0f1221ca8d3c3f306f606f48d051a5863a003a830cec315122aea6b9c6f920c235ca8d1c345230e10844b251a1951627bc396919f91460cd28cec14d0309466e830872aa33304b401451978dfa0c244d74c19836e306282cc71120b146561fc880111fd464e37e8309148546461f4867b231f0cdc65e85d6a31b053c055518b8e26462638a800ea30f0d141598346a30b07e41cb8244a3073cd444f8f2ea303017c8bfc30b066d43ce49090f2a2fb1eac8bdc0170a1145e65e68bc5184b1bfc61251778f0e230a8bac4bd205527d61c189f4a2e721243b551718f02230a8b7c63f1f4d45b665b910ea2bb130c72451578b5e197a8a9c04f00ed450656a88c2a26f0bdc44a42e585ca086a890c9191219446e31280691b52445e62c8336a22b185c8425107832209ec12b51038f062c9a0c9c1930381440630b85ad0bee43e66fa88c49c7706c471d50f792463f62876c99114c942364918fa6926f42343838936a1c31fd443650df95da288c32d50db940e2be2829c39120a5436666289b0a16b0b5c2284d9b86fa366a857c701148542ae150840c9ca71e146b94c9f9162327a6b9c1bd1ca529b66b98a6ca1331ad43598038a11f01742ec50619886267a82bcabf10d941260de821e99d320946745045830618d4700501f92ca404e4a780129ffb088c10f82a905c93fee35686ec9fbf165c7e4c02114993f0e25587f720ed3e163f1872a9c7b1c2487c4e2b8cf217526aac3dd2045325e03485d8987718f45f24c078c62301a56cc753114217ca542c68b07da24024d4c31922411b361f585fb8ffa23fa2b1ca5314be2a046f38fdf21090ede14488fe85b70e1c0b68454843b10dc14641d58e0607643aa419ba23e179a05cc7912235011605c83ab060e2ccc0cd8f7d07d207545eb804506f60e041b48b7116322d2449088b517a60edc5dd81bd0f0a1fd447f8af315ea2a2c4e489ef157e386c83b872d06762f1425186f50df61bf402e8563170a12ac86d806b00c6254449c879b002625748af82db106a355410e45638c8e17921dbcb3303aa2f5c0228369169222d41c08b1906ca45aa10bd0b1115d011659981d517ae0fa41d58f7d175e0c1c1db8bbb15d606f45738bd313e227ac4f98ccf1a2624846218a01131e2be450e8b711c723cd447f8f8522ba1a143f0899313a22e1410b8b19021e011420c86131692177c45a84a30966443c8588c3b1789085e5d78685170a191c2f185df00e2128c8878bc51162212438888af17ee1f640d5800e808b2ebc3428b8502da043c565841b0c862ebc3428b85100219d41d58f7d0bc6177c02e84a3018a02fc10b80450e5e0ef437e90ec876f2ccc0ea8bd7175e0edc6678af91c721a14226d14d17090ede59981d517ae0fa45d7830719062a145c2868522ca38e458c8af315f227ec4a583b70c2a2e5c775839f073226a45b843b78d0a38e457b8a8115e627ec18383e91666459458c9081190606c41d58f7d076e1a5c2268e3d16e217ec4908bd2889b294c18390e10ba90ede5998c8303661a1471c8af314a6420480f83e9060e0cdc03190b515f2252c57b8a8114be27ec8b283ab1efa38ac3668ad902ca0edc5768a2315e6294c169844d218e43642b185af0cb52b665b8892117a63fec7e59085172d2a161f48307066e017459981d5222a2f5a4d4cb49076e106482446cda1ee38e20eacbaf0706450c883419b96662ebc05c8bd90336245c4898b7117a6) (q (ReplayFast.packedGroup 6 0x2b542ec83390e4e231a90ac3fd127e2832909c6171189484656f88c4a41f1a3447e520d86da450a905c4870a3548162d79204a41302442fb520798260d1a6b9c7851ae548160349190a40726b45694cf183be0ddc6788ae899a720dc37f8cd2a10710748415201870a446a8ffc6171bcd47f622a811708a147ee2a285471be147e68fb8453023204546f351f7823e046c6f343c5878a09ba8fac91d121947ce1f48f54a3e307d421a8358a3df06fc1f78334a3db09ac3ec472199ba1c8447e51eb8b8e290a8f4c7250bb1479e2e98338a3bf1e1c8ef51e590924332390ccb914861c842ea51e386721ca42ee51e1826e259a8efc383037a1be43968a871522310c4d68ccf15b60ce42e288c6a3bb1e1c0de91db9bca230a8ecc15902a60f528ebc6fb0dfa24ca8eac2df043537b62d6861900d237b452d51d38c2a05b46d691c194a21b428dec7b311c146d686a81bf036e468e0359179895612a460d501f935a2bb261cc6150b5a296c61c8daa9fd3160c3364f9390020fd44824e4d8c52178a600c1bf1c99242e40a8813005123360ef8701068e023c49c4831804a008c41845ef8bf239743ab4219899a133c600401191622f1445a8b4911662e5c4668365060a242c251801104322c641d08b3303be17bc5c285ad203e2eec8048bcd0dfe2424674881b17a61dfc8bc8a9514862434477840716bd17be251901f09822eea10cc011121622c45e288b5169222cc5cb88cd06ca08645b8808909460c142f78f93170a16b430c80691cde17645278a59182626441a2844b017d3e4e5dd86f711a22e842da8f93119e2d7a7c9c4191fae0d14562c9ff114d234675e88cf921a242420284070aba00a22f7c4a31f260c148e78e6e843322cc5cb88b50022242c25188b1119a0d941ce901f1aea2eea05ec5af0ce236aa008c90b094622d45a4830511622f144598b9706ca2f6405e8bbb00222c640448219073a2ccc0ef84c1068e2e144fc85ad0c3201a465c85d884332c642518b49060a0d948d14011915202f45dd88cf00221f843a081b117b222d45a4830511622f14455836507420e7c5998ac916e2077c1f9833513d6304c1a1841708322d7c1ec83d1053a3fa2008c0bd17762f6445a8b49060a22c45e288b3172e233c46888ab11520d9410c8bd30bde271c4fc8a1d152a2aec8da83a1073e2ccc5b881df0efe0fcc16f8347068645e4562821b10de088422b807f011e024420b841f16be06c40d98835107a00440ae8d330e823dac7d48bff01b20a5449a8029090646ee037800ea36b17bc4fc80bd17762f6448584a3116a2d2418288b1178a22cc5cb8365163202241a381df16660e748d1cb7107e639bc7c9c4c1170917be05e8bbb1216128c4598b97197217bc58c84c1170a325e2d68619192d17be6898cdd04322f4c05e8bbb17b2242c25188b516920c144588bc511662e5c46788d111520d941d0839f16662dc41f982df0bde0cd419b8ac5120a23fc5c281b1037206cc031806b16be19ec346889b113a239c3a08ba112ba2f342ae8939102a13344ce80290a1e394607f866c8bdf0fcc68990e4843302f45dd890b094622d45a4830511622f144598b9706ca13045c285ad04322dc41cf839d16322ccc044861900d2077c1a38e510bb108664598b97121602f45dd84c1170a16b425a84bf17b2128c45a8b49060a22c45e288cf119a234445588a906ca0fcc7378b1907422ccc0ef8f9300ba01ac8d181b115920cd44f889eb0bde251c609827705b20d1c1a18029043201fc20b841900222d7c06c812307b1468e3a08809179a239c37f89af15e623fa2f7c5ad13e227ac4f989ef1532304c6a68cc515e60d1c1a18091083e17bc2ea868d0d0a309c5d78bff0b52133c37486970be517be2f785cf0c2a240c5d7889b11ce16a43ad8bcd106a20244474f9386ca2e5c7378b190b5a0cdc4f98cc50bb218545d785a90de61ba406a8f930a1539be2d6861900d2295c2ec40bd97b2242c25188b516920c144588bc511662e5c46788cd11a20d9437b901f073a0e845b88b1907e602248e081bf236a0cdc4f889eb1886304c6a683471cde2f4c8dd872b0e9e02f48de8011129e468c2b08fa302ce2ebc2d4850aa3772f647378365116a22c44598b971216128c80f839d16e22d241d08b1901120c141f988d1119a233c8e091b5066e27ac60991871a2628740df820d0ffe46ec8dec365116a22c44598b971216128c80f820d002a02f2737c7f51cdd059e24b84e8817b22d45a48365116222cc5cb890b0946407c1ce8b7107422c64044830507e60cdc4f58c13068a10848c389f3131e233c46688d102ce02f40ae816d175e474c3f087f50ffe2f4c61391bd0ac22ffa8e9c8cd11a239bc5e991d18b521bca7d1c61d0d3e3e8a8e0cb9701122f645b883f3041a2f1437b84a3060a0d9419a89f113d627cc6898c43182635344c78a1d0e621cbc1a39187068a1f843fa88010ffe1d3c0f2842117a646ec00a8167184e25645ff8561237a017c49985b7092a15b42fe51bd972e0d9405e80c102da18645d78b850b5212cc44c84e90476142a0b3c06502ce02f28ddc3f312a2254c61389e502ce0b8c22b501f978a1bdc38e8b49060a2ccc0ef81bd0ef6443c5438a9118fe304c4e78dd10eaa0d1c10f84cf1e620244044901e921722d45a4830511622f1446788cd1156) (ReplayFast.packedGroup 6 0x23ac1f49224a75301a41b583369c630fcc71853a79d26013c68553a5834e080a9d1c78f116223829d0c92120014e7e1b481bd20ee32dc741539d8c3649ea9cdc26d0fb14e661f981bd234e2bcc94b8d4198863502792ccb915123c929cbc1f106b54e56004807a9bbf10646ef53938c4e37729c8c45308ae0aac171538f8f6614329c6c1e90ead4e2e41f82e09e4b3c942ea5389860a0d1a9c3c6851b314e1637e818f0e592ade55b8846a70737040f4511b8f061be488d53818a9a48529bfc1b11ac14df6544872a9eaf0c147ab4fd99fb201da9bdc00b00ed4de646b835ca6ef12ac72b5375850a0a2c22b53738a9e152436b537192a2004a9b7c6f70ea949f61be927ca6db0e64056536b871245da9b4c7f912b12a5e0ef8a96a6cf0924123819d039d4d96405890892b7256c171536387e64d8618283369ceb22ec73a535f8b5a395a9aec3f726b71a3c480535981c2037c027807aa6af0e6447052e185ae4b827e8c35d1fa20d629aac65b11fa143c3f087d6a6a701a419e5351871e3b12869c57521a54d3e4b786a692871fd43c18942a69b23f46adc4a31ab54d2e47583e311fd4d262b3857510d947a68f48e0ca68f14cc3335345802a03125f7c79317dd4d0e3c48df2a2371f8c6b04d39870a446c0348d38a6830a14228533f8fc2219448783db08a108c61b1823106b93a2e3f18e8aa67b230462d872ea677105c7b45339820e0f5a3f5c7eb0e59034e069807c9e77344c66e83fb067a334479d5337915a22a41c7835c9f933f242cc4d998fea366273cc7e51cf14cd69308452a6671a14722533189361312997c1070cd94cb61b48a82a6573bec10150178612405a994c0e101be013c058477191521dc2993c8b9115d4c962cc86d4a64707cc12153218a16059c286531f902612e43eb858909414c7617c8890a5eb1e4c97a531b916a1ebc98cc39711b94c5e3f187be9f8b2b4c609889f068e023c04483430282226c56d8a99128e1d54798821912ca06d44a78fc4a5db239c66e8cb9113a1a142ea90d500d64bb4482526586be49941ae531584da1f7255bc941156d4c4e3c188c098531c643e5829f185234ca988c8fd12021fec1f6895895b331fc6a68ad8a61f03fc097530d8032141a985c2cd088a00d442d530985be2ba4656886ea60f18b42ef50518b764142982c04f0bc54c0e4868909080e343a980ca8b13de467c39752ff8b5218f437452fd8f324bee0fb876aa5f313643b752f79cc231e40ab80aaa5eb1e6441952f38b52249437952f189b2003a977d251061e24e247bcd1319ba32e41bf8d9d07e64afc86a889f11ce334447b907525db0a2460c854d25d700845568802a5d32fb462d8dc49fd33fa43344a518c2a01ac9728a511bcd4b9e182836706854b960b586870da14b8e0968076a5c30b744b35295837e4a528b0c48522c142f6034816d254e4a3406290bd25bf254400a52dd945612ba8d9c369236546d68da8de6a5b7337452188fd1e6a122434486851e29415e82b8adaa5b3316c6ee52d78aae14da96ac64500ed4b4e90188c0a5a3245c7ea52cf8aaa14d21e2c29307894b3614c82fea5970e2c0b68d00a593049c08452c792322422962c29104dd3ad61b683051d6a230a961c711258322dc3b952bf87e6241260cc4ab0952306295ec71110921db295dcc99099a147c4cd52b78dee4abc95692b5256d4ae62fc85710bed4ab663e8aa925594ade8198bff04360a1461352b583ba42943aa52b3810e17dc09c80bea56324747ea52af83764ab60da8c1aa55716b42ec81bd254e12a419c833d11460c2c8fb872d12720a2c4ae52a9871e10bc7b652a7836e0c2419c52a5871e0d62951c089017d4a863d6929f8c92236a94ec6491fc9355e6ab85d8a5371ebc472516f924645ba695cd2b19054a66388885523d94a5e47f889b0e594a568ca83f919a14a4e3c388c8a523053c056528f90f21bba946c3ef037e0cf2945c5b50d3217ca6a4cd4908594a2604386a521094a1e16c81bb04354a161ee8307150548d610282cb24694a0e2c78506a503074c122527f82da02fa47bc89d11ee395a93ec6851b5a22946d5527b8b6a1a642fb52798d0a37c293bc91711b946163ce9184a4eb1c04939c703127149c6333926f8b161f5a936c2bf05fd49ae1c89269814233ca933c0a10c6a3442932c2c90409498e16f83f31da1498666e8a1ca4bf0e440c18476a4bb074c1b1525b91ce240292cc17b0dd5495e4df81e8a4a70acc9295255832e063c19a5253855211427f9c70b1fe5494618885b31485493e4e089e4a49b1b5c2b3859890d71b5c4358456a497239c56352498c32296a923c67b11d22402922c5af0cf6175a80ec3ef2039490e1f7833524830a04228496b80c625aa91fc61b07e205ac680523d87de0cda91dc26b07b148e64db81c0a46f287466e8d9ca46b0b0c3ec523384d61f7a918c2cd088548be1828367084202441a2507587e241d2680c8c51a02114a6d9c367083236ca916c79d11c148ae1f9911aa4531a647b74dad87e601a43428623066e27cc4f78cc515e6175c44e8d9c94af01a430c8a571b59489e49087ad11c948968b188fea447080c3b5522184061dca90fca2b129e004c03484aca43b1ffc83b854b11f9486e01f80eea4330b0c13845fb87f217ea90bc8c51beb37d42fc47279362229c5218cc5199e))) (q (q (ReplayFast.packedGroup 6 0x5b41f98c0b2721537e0fa8358a9bb1b6c2ef54db8f3e136460654d9813a0d62a6bc4e5001d535621c94d3887600e25f7c70917dd53468208ad4a99f13943b954cd871e5282a65c42f07a553269e99350a837162ca0d54c7814e1842a62c85510a600e2a61c9b712b9530629994369da30b7c76854bf82560612a5ec2012977429c30854b992ca52de4a78014a96b091c122829705fd52ce01484c30bbd32a6654821aa9631dac1008d50a95f1e7c3b654ad8c82178aa14c4db0c15504e3589428855f2134177889284f7063c157827b282552ae0d381a1048552a6336866702a61af2a53c77906da231aa52c7db0fae06b413754a3872233ca6fac6170b5a37d4a2a54a183f222e41af549f8c4a36a2330c67b0cc1527601b80350052042c298888b060220a4151488b9116220c151549b8cd2199c07f852b0051504e0f59413038152664fd89af0e02392a68ac4511a2a0cd2a4bc9211d3552561cc83970031524e459862d0c113cf62028f3ca9231ecc321839711c1523ea478b0306e62bfaa47c38b06f22cda8cec6f3233a1ba2a46ce53196e2b9aa45c8b10f3649daa44c1c50e850b6e16f82daa90f2b8437b8ceca90b0064282419588320652a41c2690071514637f9450a9031e443b5547f8dfe514aa3ecce9121d51ee20083ff005151e661a890ea8ef2434484840719d151d628a8966a8e724649815471885e0d6a9a0c28b268149061439240a8df09841e8546d909651ae426803899fb3a3c3eb87dd058e212c01c4cab8ca233f4655546980e23752594cb29164e1e045d84b298ef21e1c594546797721e1c59852038b5a480c90954658b6216cc629546387a20f4c132946181fe00a2a2fc779037e31f41458334a8bb1e5c42784dd0ed9516e37b87790e5537f61ca8dfca8b318bc2f2545786fe2fc2a2ac6171181514e183837f28a3480c5f847eb8df21faaa27c29d039d40861ca9020a89b0df48c0544b8aba179a0cac373032a230aa24c91f1d354986930934a80c3291c5248a4b12ca309c0f18061127125c636789711f91511e3cd85070a06193c00c5445902e1f62a21c0290a4e199a947c877251d4f4e45c835f0ede4f4c3b55441809e02aa7a1c1591e853486690910e94130da40ef877b0dee06f43978a87152231fc60989cf199e4dbc3ab8343068e4ad410d8335067215cc0a082830892046c4b28a08a87f0b2c101543d801600242628027039d50ee31e85e2a5df227c977543997b223a45d051db8f06476aa1bc7dd0fae0b1c13754338fae50cc3ed543586e6392aa19c719058a09baa18c81b121148b6458922ca5370e74490929aa85f1cfc3a3850d0e1e005c0e5542d8b02127429a542b801a14bc13854298a5600a407c8668992b1e7c64a5427814e0d8aa12c1c51f394f9e0a793e6a8470564a10c1510cd1507e07f83d6a83b09943ec541b859a50660ac8038a82f136c30453cb8f624f2aa0ac15927ed504e4de89b2a82323c42d78a4287eb0fd416e8450a27f060c378419595be252c5698c1315aa280c66e88eb07c60c344e5934b0d9a3ecc1dd83b90a9e044c3f2895924a6065489f521b8cc2196c09f921aa81f1ec444c4bf98df22fe2a06c0a5001d502e1d08f4ea813025c0075407851e0beaa02c6e103023cfc44a540383ea3612a00c1651f494ffe0f98244a7fb18cc30453fb84021daa9fcc5871a3530a6299852b01fe041c0148c29001d4fde3578038a7eb16a432486e8a7e7185434c86ce9baf0d9c6eb53f18b5a4fbe80f88fca7db2d540de8b1ca7d72d643fa8b54a7d301a49d553e780aa0422087c3710832043a5ccc6f71cf52dd65ba8b770cf62e629f2c26707a14f8e2bc85530b554f862088666a383188c0b691c11b554f7e0fa835aa4ff01a41be927ea7bb06240c5812927b7005c06e53d984d634ca9ebc12d08293a1e1cb83d9034a0812620c5ad0c2a3a1c45384cf099a27fc7254c3d987a31029eac5090a16156426253d382aa31a29e8c1bd197d4f3e2518508a79b005c12453cb802e091a98fc2cb00714c5e054860ca5db2dd447e51b386664bb27e9c8a11fa546463fa91b299a71dfc6694fad8b5e4642290c7170a4137b61828dec9f0f1edc7c34c018fde30026bfc8a91f59216618d8d7e8ee30494014476d8ee21db242bc857006e2162977c8a325dd34e63128d389cf3239c73c51f391d647ca678c78119e1464618391908a2323ac28845218a424c7a902c307240948ae1c5922aa3bb0e0c8ee4ded86d637b2944c6f9262d4a161bd92849b5b0df46d6515d8c324a2280ec37b20392a164758a849f8f20748ae4fc38f0a3f0a366c8eb0d992aa63bd8aa8891b12347e3503991da40e27cbc58b1f2d29a645b8a689af723ac6bd44938ef6124a97ec85125f942a645b90a895c722c45714d7f917635fa98ac7192629499e45d9266a3e30e3c8f8419984fe06627f8c2c31fe10f160d583c4a58b067c962518d80aa46329e4c5090af614326a8cd5100714a4602a9290a78f0f4c1b1814f1cc602b29e2c07100b538de310868511922b5465c8cdd1c6e17529e1c1cb0e894f0645d88aea77f02fc9dec99114b14eee45a839922d54ee63428cbe9997332c2ea53b78d0a3aaa9dac3f31c4b0d9c71253b3863a22ba6dfc1651b7d4ec648b8908a75f0dfc1f98cd11b394eb600480768ac72bcc2b18af6a757) (ReplayFast.packedGroup 6 0x453c33345238346148c39d87910f561e9cabd8e8d2afa00e40ac957d284200e2abec2cd058a1f62abdc4170cce056401c8d1b058a06bc18183192af32ccc5eb838316662f145eb842b1691148e00684c50822009429155779efa2f62abac925112955ce99e9571aa362e12ab7cbbd0eea2eec3978c4315b62ccc5b8936b17ad55b66218adb11862f5a291c5231d3f05640a8866a8a47002474f41a38346148c27e803500123fa42f1956b824a0422aaac7a92aa701145af4d3d860e34f29cfc3e9273d148e0d18037006a128c3ba95530e1e1cecaaa85230b0214c42bc858322ce13f43d587a3088a1104ab4955b08d354d437484690dd555a645d86089aaf355c460556781ba037c094807aaacb1bfc3aa5563974a2d5c5b4913b161d558641b955f8dfe33c2aaecb7f19de2c4aaaad5530e761c3c8b381a32aa600d401b84410e1e128c3ba95550cce1adc357858b0fae1eac25f95352ab733244875535aa6a0114aaccb4f0b5a2d32aabc4fd09de1822aaac7a32aa52e8e5d18b78aaa7068c01a84110012003426280251d3d5536487845d12110d4e35b86af2a8d068e01b831d03463fa41e6954d0e1e1cec3d2878d06a555360d187ad2a9955463978f87037a2caaaa6cfe90786243c25187752a9a1adc2c186af262a551aaa7cfb7118555360d18fe90786199c29887970f62243ca98554797ae551c5ec5531977a0c061808bd899832f5c5998bbb037a4cf23afc2fb12562252180cbd716662eec7c891dc83470c7401b875f1fd20f34a9d81a30e1e1cec3d49531115d068e18e875f198254ec7f483c3121e03fc1e683ab0012128c18086b709fa13fc3d984bd0bc6068c0144301863a1d7c660953b1fd20f0c48780ff079a0eac00484a30cce148c2c08029292613f427f87b30bc6068e18081a3115e22d4aa5d1912a7b117c5e9519197722f0c5988b4714130c14504446597a62f6422fcb3317762f148c88b48860300dc01a82a30602117c232842f265201daa9dc71518d933063af87a7198154c645a8f79841206ba660c75f001a128c3ba84c508220094013855909fa13fc277879b0f663304a984bbd977a2ecc37f8bb099831abc35b93150cda0f341e181d1006e0024a9e86f5121e3de4a9b953b17a22e545e58bb917062c5c3f185ad19813de601b80352a96110c7bc839f00f60372aa5c42f125a3fd2aa4cbaf170a18545cb553d863a0d4e0d7820906a622baa9dd53b293b55345cb4ab991ce2f323afcab90e761c3c18e949d0d6e160c3af88af2a7a19b23afc70f0ebd54cea998bce8ebf0c74457866d0ebe0f340d7549d95721cec387949d0f225522a9acbd917b654d4aa5953311822b5465c954d975e4edc5c2553397922e04a998baaaa972dfc5e78ba90d0a395aaa4c31d115e19a4a9ec8bd079a0d4c0d75531a62a215c2c6549d8e761c3c18e80371cea22bc33488b7079a06bc3d5820895733fa4aa486650af213f455c86e90dd611a4a4e4ab9aa623fa41e683c32a921604332852301fe00a427e954b0a62243c25187752a7a1ed40e182a305a20bcc55c9547178154f63cf953d17a22f545e58bb916621f8c37c91dcaa9700dc01a86091cc222ec3da844303860bcc15155499fd20f0c48784a3262a199c35b86af2a7a2f62aa3d543147e2302aa1cad515123e22a9ec7752a7a28fe5d78a3f17ad54c600684a3098a1044012802709fa13fca985541921e2424201892eaa7b55047c45531a62a002420b87750cce19b435b86af079a0f0c5ed8b852a7a550c488807b125e11a4231842f01c22c64a988a89197233bca9c554397b21ed45ed87752a8606c45dd8bbd267a2f5aaa1cb8517b60c74aa181a903e2551645e88aeaa873b0418e81af0dea54ecaa095390e5637c45d1c685174555066218adb11822f5aa9ec79f03a254f2a9fc6f9267954f638a831d035e1d7c457553b94aa310c7c4553997262e2c5c88dc5171d54dea9b9539160a18745bb55398c2a1864585553797122dcc3118b06aa6b2e245b98b91171e54ce3428e78aa6327e456a88c1168a2c547ab8b92aa5f302447e8b610d0a2d925e0cbd116de2f2c5dc837f25d12ae65e08bc9176e2f3c5ea8b6d07e620dc4738ab8a93b148c18e80090cd20f341e180ff121e24a446587a70f6622bc0d1949caa5b101c014552b916e183aa94c0ff025a0f5a6ddc1df1b75549e35c8038aa4b00a42958f98aa4705540a783d8aa43053c02a80b0a27f249489f551f8ef24dbc65888c2aa3b1e8c697551b8c42185c5d786ad172d5466211842517fd545e18e83e916bd54560ee951390861d52172c1d905c954463fa8d60aa1f0bb4a86c43508fd3f1617c8799048d324e0ef8adb15324dbc2b98ad31826227c7e2834706863cc426881411925542e7f48e8d0cd954262f385df00ba184c6668336aa0f2434484881119d2049c09695059fd219b474685e6aa0737c42ea85af170d35a62d48d68aa0316d434c861b0be553fe18a89aca9fb2a7c4c454fb93c20b82a00d40108a914f638487930ed50396072853ca9f30e2481154af89be52baa7bc09b00b553d604c83a8a9e7394c3f19060a9e3054c18b83d91e860a4c13854ef863600e41009426a1b7436c1dd54ed92b253ae4c980eea9cf539c1ec54e987220d62a73c2c306c5539602e83371a3a02faa71c3e91e3d505e3159416a9c3)) (q (ReplayFast.packedGroup 6 0x8e439a957d2842116a74fcf970071116e3338531007108e611c81a306a63a7ca11803908b63fa27d8c66908b7550c27e85e28473068c1a98e9f2846128c01b82cd058a0afcabe8fb117ee1bd445488ad0e2214ac00784fd09fe13bc27d94690bc6550c02780730cd2323401486bd04721ecc0e682a306c2467448a95d886c3248c22d42398bc6013c02e82c90472243c484955b12320f6c1b0835f28670d945eb933196be2f145e98bf1060e445a11cc2bf05920b343ba823906c255d4ab587b5047e06c45eb8bbb2b7a55b43974239809e0afc16282c9086a0d7caec823907513a7e2088e9f1f6200e43338f970b164cc401394329f630b347d89432888356d4a85435383460d4c39d84412baa572c23495dbaa9a32d2aeac037058a0afc746932f0cda003c1e180ff09725752ae9c00f2a9b00e42c1932e88d33124adf866688831104aa68353098211a2ad2cbd72b7a230a234c3530f4e11a2ac7c9010d0a2df478f8b7eab0b2d7c5e68b8517a62ccc5e28b9716920c1cad25555aa9e2f5aa9acb5f17b2538eae68d7a88d311a41a984170f221eac5dfcb5f16920c34abc446988820d4c2518775086a2efc45a88bb08d21eac3d1953488d3199c3d18468977f110421a835303462efcac294152aa92efe22084352aee572c3ba958f177e574c5eb95db29c62f62aedd3f717b5538ea7188c0aa6b5054a9a55d38f460d4a234c4a30eea3a342bc84fd0f5611a2ac7c3530346561639a958ea9c72b5466e8b5f179a538c5e94441ab960d4c39a95ab06c2110401b8e8d2b0a574c484890f0cda049caa1810906364f0445784590d7a22e436d85e32b89575e7dc88c2aba7572c22080371d1a068c15f82c506a61cecae984bb0986003c33680fd2bad576603995d7881e57561518028aba70d84ad595d3116a22e445d95c4aba70d4c3d395cb08820b2416695ab06a61cd4ae984ef0ee65712ae9c1a306c20d4c27e84ef096a5746ad3860eab9f55c44605585ab96561422055cd979a1f945e955cb806a3a3474f55c9860e0f741dd55c787e638daae2cb8516be2f345b88b97178a2f5c183837f0dfe480aae1c3dd240148ae5c28b5f16e22c645eb83072455563e45786690cce0164adf435386a6563c0d1950b020e5706259800eab7f1264007558f86a613f4ac755b38c5256caadec36d1691563ea11958eab77013c00755b98c26148aad9c8bb0c1a182401c80a709c2003aad3c0a7001d563ea8595430bc5561601b8e8d0ccd387602a80ac8a472f5c4608ad51512148a1a9c41106a6561470e551b97762f3437c8cc09c3b38741a981a32a3656ccad3958ea4431e744589220ab1f128c3ba958eab4f546c18b88b52b4e1044adbc66d2b6b041c00755b39c3a1eb4a8dc4111d3e128c3ba951b0ccd56c60ef8c249c3b0d4c20881a308620b1415f84390cda041c1e180ff001e243c70e556f97c62d141b38b6c9c3b128c3ba84b100520a8c0d88e1d2b1e561a70ec7ad0f2e1ec4ab74459919622ba1a9c4111d3e13ec2518e1d06a6110401c86670d6e162c22c93b10eea2256ad88b8488b3246c44a845912210d4e2088e9f09461dd401c86670d5e0d4cad1c7b32aa5546e1a980389c3b546caa68e1c88b7116c37948959236225270ec4110cda546c01983612b461e6c45a8e1d2b5f4b2448755a3882219b4a8d866706c213f415f82cd09f613bc25187752b462e14ad795b1972e2f5cad48c5b28a956be35688bb125e183c48895ad824e4f9aad5cb5f11de2f32ad4cbbb179a2f4c6e28bd6ab4722543d889192aa5546e208866709461dd4ad195a9086a546cac7c79b2b1d546e25187752a362e12acdd59317ad55ae231959aaa870144ab5551b97b22f5c5dd8bd32a36550c98955a9aaee128c3ba959cab4f126c45755a58b5a334aa99cbdb17022f545c985ad2a65568e3cb87b10f5a54c2acfc0552b3e4632ad0c055015a567eab580e0ab371184379558f8f6655ea7c2cbb917963e145e84ec19d8223faab9c60f0d7948369068bae8a473e245ec41a38346508c01c958f2b3655cc291559b8e1e1cecac64523ab1e068ca1180392a160f0c487831d075610e421884a30a4654ec9b587752b361ebcacecbd917762f4c5b88f8917f6302aacdd1912b2b2eec5a48b33178a2dc47c8830506d20fcc5414523ab1e148ca8583c3121e068c07f9423007210e415f82c509461dd4aca95992af612f401481c3054556663d89530ab2f0fcc7aa5595ab1e068ca1180392a160f0c48784390862128cac387750f3255faac7c1a3284600e4ab9958eab272eec5e68bd316920db49745591830200a2ac7c0330a46002427e85e32ad6542aac5cec12b162ee2ab9c7192af9148e0d185232ae61c3c39d958d007204140ac866b1d1a09b43ec87910f462172ac6c31d0592560613381aeaae7148c0d184a30eea104498a866702b200e468d84392ae656043d987ad2b0a55eaac5cbcb0fc62f42ac0c159007210e421895852b015626a4788c2ab0f560c5eb5585921e0f0c3365581a62a2f5cac087b12b072eec5e68b7117a62d241b992e8ab031dd498a957f97ae2f645dd9543229d55ce133831d0eea1e6c38a81af03622eec5e68bd70df255caabdcb3317b22f145e68bd316923e240ef8a8718fe30929b5cab917b1453e599936b16e1148e00680090a461cd42628411004a) (ReplayFast.packedGroup 6 0x58e40078bd70bc601c4b195639897a128c843802917ae178c03a963395e258dc4604187818e3e149f5879f09fa13bcb14826f030e1af4298962dac5e178a0c3c0c71f0a4facb148bd7124e1e7c27e84ef04de12f427f81a309461dd42f186b7007258ccb16802305ce097c3ec82cb030e22ac029860f29ea01dc06481c3047d061eb1996310046097c3ec82cb2c4e003c0388187118658de56a8a891c7f2eec8988e3eac5b58cc0148075025a01cc094962cac6722a438c94f4ac5b017401c800f2c5a22ac18c94410c1d58b6b188e95001e222c1608f9d08fa06c4a478cc72b1109be2628411004a009c336912b27ce3e2c00494371152183c7c086bd0fb600dc137562b83de06ba677cb95170633bc58b5629818e3e149f5879f27c212f427e95b8ac4f070c0d7562186ca11fab08c03310ba0baaadcc6670a62178c7d8962b2b3300cc42e41038206003a9f5c0c709461dd45ec804517ae2d5458e93ed16b24fac399838318b62ba2ac8c7111eb622dcb0486b9007253143ec877304be3fc2ab9c7111eb6131420880270fba44aca41943697bb562c5ee4e1d807207d41ad8363072a38727c2c4a30eea3e14adc9546a94b24a437781490309061e1b28187291e0bb423f4f8589461dd4a524bdd97b654cc5ee88c115aa2a247c2872b1745551eb0f9610a94b1044333852397ae55c4291475f8d624fda1d4c4a30eea551a063c7b12b3213bc27e80c709461dd49b28823121e21ec48c83a90bc604b420690870526511437a88a929ea003c0388af119810ea62628411004a009c333866d22561f5ca528f8b00aa22a401b9572818f031c25187750ebe1ec427e8797075251ae0bd92f2875301145ad8b55163a4fb45ab8383075144de1f483bc8ebf5664a36959909f613bc27e80c70ebe12f47d885e32c5e14c4445946b0fb222a4a7a86bd124a4bcc89b9590a9eb56ec307546b8bc658bc298963711171c64a4187d88ebf13142088025004e199c33687d70fb63e2c02a88a90e3209bc307803705e255d435e40c78f62031a1d2d12b0a5600cc175866902ae1ac402d96290ebd0bae07c81032c65081e1b1835b29ea003a063c4ff09fa031c103912b0822178c1d2963b0cd2049402893e70292037c03b4207ab3251b4acc8797018e13f40d18775111612f42f1962f0a6258e438c87d52c4e00e4103802905d60b3a445cc151efa128c2628411004a199c33687d71f161bd401d9620818f56643cb84fd034658b425e85e3018e222c43d946b2c771ac4aa9546bac2a554a445c4a30eea58ac358804516b62d5458e93ed16ae3ee41d4c8c318b6443a063d59909fa13bc3cb90b12c62068cb1685e32c5e14c425e84fb1f621af4a359639081e22a438c87d507520734014888b05461bcc8ce82eb018e033c7e856398fb2520cb1bd63504be00e2b1ad623005158ceb148028ac6322ecb0c88af014e3602b17c6672c3a19b2b16c4c50822009401386670cda054c7c58e6927ce0024a3694370fb622a47f88362ac5719a43b880512c53421c0075627804a1314b12c5e32c4701cc00743a9804a13142f1807500e60ea41ad800f03f600e2accd599258e1ec4aa9562197762d7c5eb8bc516662d245c29571061a077c1bb88c715aa2b6c5698a8914862a64609872f0b6237449b78343036a24d42b99518ac3f542c2f1961d82a6550aaccc7972b3126a635b86b91176216401c89a9001d586e9f3866cac3322ec307561797562c543118b80ac2b13f427d86e8aa8f555caa35613ac224f8260acb5d17aa2cc45a38b6f06ee106460a56118cce3ec401a8e8c8b1b1abc2c6560f887200e2b06c317116a22bab05cbbd15e62bd45458aa50e562ecc5da8bb111ce3e32aaed55d1721582645b8608ac0f0c5c993560597762ebc5c286212679577e5c28b972bbe576a71fcbbb17a638fc5ec55d595e22ebc5eb8b7117b2575458c5603916e580661888aeaaf32d241829578abff0c740e655fd915a1c64ae555fbab162f0446188e715aa4df45d955f9aafa0994afbc7d90fba14c442e55f5a62a003aaf9c433007157c6136800eabdf20dc93155ed916a085a215c377085557ae48b8d74a2cb2ccc8b28b18a3832ebc5c28b7123822c62af4cb830b5a2e52af3c90117b14d7e01a935eabcb2f6c5eb8045169a556472b446188c2118c37855e3835e003aaf0cb852bbf189430b8b06abbb573447e55db9ab237c27b1c26300721c647b155d982aa0544007831b00b557561f992caab97016c0074c1596ba2d1c5e18bd5182a2cc2ae0c1f90ee54d7e01b844497bb562c9af823915aa23045ee872b18862bd447e8bad0c362e5211cd58b04714d7e5db8bd51b322f3a7d3c9171f4d3e5e48b90309d3f2de49af8bb697ef0c3490143538b5a185c72b42399512337447e8f8483470d4c5fb87352afa08e40d195cb02b2576a5fbcf97284608e4ae58bf72a9a068cae04bf7ab963e5ca11823907560d4c0d184a3006e0b3421882c5087255f494c8bf71d3e1bd445488ad020e14ac1eb84fd09de13eca3485e3288201cc64680290d7a10148ce95d50f5a1eccaa555d58eea24a43d88bd7172e2c6430f8cc0ab9708e41a981a32adb4d1cab5cc49001d50861b988c29f2f08e41a984110cce506c74fc7db079a19b25fbc2cd17ee003a11cc35304721cd4abe81a31f2e056474f4f9786a6))))) (q (q (q (ReplayFast.packedGroup 6 0x58a43cd87ad09fa1314012841109f6068c25187752c7222d4b0c8e692c360d729c3cbbb17b22f145e98b85175e1bdc7be9386ac732eec5af8bd9178a2f4c5a486f70fea3df418695e52186466a7eecb5f178a2f4c5998b711fba2d22b1bd62f2a163a3401a95429c5f58ec1748e2eac672f648d8cb5f178a2f4c5998b7123622d22b14c7a7018d586646a839923394e7e3fa939ea2db06f48b68ae0ac2b16b430a8a8cab9f1fd494255ad9512538e55d886e85cf0b9c5e14e698cda44ac7345279997237c28d6cf7d12013a9e0ef8ea6969724041f48d9d16953d461f491ac8213027401c40c7818e0424484890f07b6128c3ba84fd09de13ec26087910f5612fc3d18cc9125e56b45eb8fb911862b7c4a58ad31a9a2b546898b8516be2f4c5e28b33172e430c5b890030c2e355c74182df083a106c03181b308ae08640ae8f510be5042606387a3021103261ad80c906c52e9e08c8456971f2f2c5c78ba724f22df2084c109018e538cae755e58d5a199aaf1c7e510dd573e3c895618f56555e5e98bd7179a2f1459995611691538e06394e311761eacaab86ad2aa5571e02a800ea9c70424063877509822f64ae38ad519ba538c5af55c7970a2f5ca2a8b96aaab42fc5af54a596ba2d4c3428b4ca4e32d7c5ec8b712b9a4d2a861d0c3170921f6358866905d6052443d887d0ddd042606387a3018e1e44084525990aa00e25dfc0750bc511d603a94ac88b724a423a86410dd10ba629892708213031c3d581092aa5065617482a28213065406384c10f5613ec27e845b0e6a128c3ba92592bc2042435688bd115e0c0c34b8b852aaa2f645cb8ad31efa00e46a682a517ae16b47db861724062efc6ab91150be643d40a096188213578406387350cd2529408488bd00b222baa52c4bf2bc613bc27e873b0e6a19a4aab860b11560154ae74c15a90655ca0cac0c708b61eac60a8775032a2f5a937cfe90071456e298926e9c6f0dfc5b84475925219a437781232949116e71b80c709461dd427e84ef09f613043c887ab2b8e2e145ec8bd72162116c0228b530d0a58c4af2445b8f5613045c2879109f613f439a81a309461dd492c845b0d2e1ab43578b9728aa16b41a9861715aa2b4c6ab81870d1a344c6a690f50be617dc03f915b06ca0d6401c81fb2469116e27d84fd24b212fc39d96150dd6060423a80290546097c22d55c7ac5201145c28bd917ae3ee45a995c7169558a649486e90d5a2e145ec8b9717ae185c1a9868d1f7216b434b88c115aa2b4c6898d4d210a17cc6ab8187007a456e5af83e916be2f1459984cd21d138de0638791081e456c06384a30eea13f427784fb09821eac71b92592aaa2f645eb8e95170a2b4c7be8fb71a9a56b45cb88bd0c2e16b49018d572c225784b0986690d2e2efc88a90f50be6050401c82a52c332f143818218ac27049c73456118e6a22baad6c6ad2b5906565af8bd316e206545a455ad8cd256b430555e3806a584435c8668a2b7031c39a915b042f22e410b515b818e456c71bc3db09461dd426087ab170a01145eb8bd9163a2d4c1c18e36a2b7103c06384fd09de13045c28bd722b61ab4ab4515ba162128c3ba8b972bc2515430b85ad15a6355c6a6805d22b5578629886af0ccd456e2d684fd09f649643d5873b0e6a573c0048039246a58ecaf080fd0cd2016c34b915aabc3068caf0866527ce58542378358abc319a402d869700fe17dc5cb55cfaae6520c00755738fb24c7caf152598d624962aa2c3b928ff04f4078546991de51fa142c873050a21b2a19d5e117262e0430c8b1484af0ef41dd82b104ad44de4759136a35b0fcc5a54f47824e3d1a084c109024613f427d86eaa22f03f40074fb180d2355a118d63b0071061e6ab811d1cad031e0c380c7046200d48958e8d0a56243c66484fd09f6242449786b1235a19a244ac08f043109be88b88c28463061c06381a3112a09bcaa2890f12123ec495883db0db61abc2f1805d2c5e04b4295802909fe0a6414e82932ae61ed4a19888b288a56ec45488ad04622f5c7479469291e4cc2a19d31f286608faab9c1872a8a22541378fb112121b6c2f1962f0a561abcb195545912a09bc0c380c703461dd426284112ae6009401384fd09fe199c336962f0f6a39a408493e70d2e1abc3568009286e22a448492b11c3a1b8c06c8bd72a8a2b4cac455459a9a2e5c5c28b49163216b47b7426f912a061c063954509fa13bc13784bd2b232424aad892e84df10441378666aa8b22547ad95731f6213f427795910d792256b0980c709461dd427e84ef2c3e131420880250cda22549f396192b353e166f68b148fa32de49748b7c85cf1a145d24187830e0b9c358866909fa13ec8d642e7818e3e140c381a309461dd4b1486af0d5a58e43da8bd7007213f427f84fb2a8a1c6400795cf097a178ca34962f00e61f443ea802905ce0b3c0fa963727d6230aae7c4a32c6e573aaa2c039094658ec20880392c7614ac5eb85e32c7a0b2c160963711860d9411f963f0052070c007804f00a60d64aa2563f825204b43798477125158f6b1d852b11161f6412f9634ac771f5c16387dcac733e140c396290d5e55cc27e84bd2c6700e4388885511161f6412f96350bc558a63338fb108214fae1b6838515fd061e7c280c709461dd49f5879f09fa13bcb14826f030e00d401986b910ba) (q (ReplayFast.packedGroup 6 0x11a65a4894d16310e9606384b10749116e56a8a892b5111060de8b20874b031c24c866d01fe08d4619890e846b031c24c849b01921dd425184b50966148a118c3ff032b09740ca41d183ea0b3a064d12b05d208c2063c1d1018e0eac0d184a30eea08d41d283db08b63124333866908d2518462f850f1d1a0f24a9d8405053a1eb401b86650822562c27e87b30bc6110497188a9035203248c8960b26d63b02332c7350f52110222dc3a5046a074406381a320e24cbc33683c708b6242446588d508b25844007953b03520d6c47a83ab09461ecca99445b818e07441d2823520e219b41e383db0eba54ec25187750f4e13fa220d60d1ef10e9611a81d1018e068c48783a508d2518418e946e874b41c433680ff2256128c3ba936b0f5a1d7418e8efb07a2098413381ad005200e42c3858b0d6e1abc86887a72b162ef43d984bd17b2116c47e8ba32aa22a3c662949c846b031c11a83a51892199c334949b18be041414e8531001e1c6460a43a5846a031c0d18f85074a101c2028ef100510e9611a81a3018e3e14adb83a50346031c7c285550cca2e3c208947b09fa178c617812d238622ba1d2c7a703a108d606381a31c3a55ac0d180c71c3a3604adb41d1846a031c0d184411f0a07447358bb083a3068c063823508823e14735823505d207441d281a3018e2f0422043a58f622fec0d180c7046a11047c284fb07493e1698a866515dd0e961d28e6bab6e2e3e45686651cd50e965c78555186a2e3c3328c2f07b2099413587d300521004096800f074a55325fdc235018e068c70e8bfa9de31554adb4e1d863a3bc25fdc441046a031c0d18bfb1b03199461783d28fa32e3c3328aef185e0f64132826b005204b400787d12a9933f661883d297f74cbc8958cfc9783234c33283d315de22acb0d4bb1971e15543328aef171e199461783d9176209940ab800f005204b402d4bb1971e19941ec826b2ba52e3e33683c90fb92bbe18e8bb08fa3055c02d4441846a031c0d186670cd2526c2988265075209940828c4918be0a746c09572875330c41e84235846a1ec422080c7075241c433680ff2c721dd448784a3080a00a425e8bd72ae2546a220c2350f62110227fcbbb179a2fec5ec4441ac720744a9843a9846a07440638441063a58e45de81a328c21ec413083d1080a0c0211ec1a9019108d60e89639018e11040d18775075241c4336912b01fe2bbc48787750346031c0e8963908820ea4838912b0cda03fc57788570f6a0c741e4823d1152550435786ad007222f40f782352a8d08f606381a303a258e422083a920e219b407f877522562bbc2028029097a100c1e483db09fe13f442b87b5063a128caa0800900f61a5c3ba86af0d5a00e470e81ef2a420b3c11e9567286606143e84aef863a128c9b58bd908b63b041ed83d104c2099c0148039097a1adc3578b8e88b72bcc5458f88875313ec3da831d177a128c3ba866728c2104413083d107b610141ff8bd708b60ea4454962703e255bc57747d1aa4255bc06c87d117022d147c28b928fa3230c56a8cb92aba1f4469c8b1125d22c32577d58b1782230cafd8aeeac731e8c063873508820c74457873b03a2068cb1c9541121e1014a3086af0d5a1ac4aa388bcac731eacb1c54618cce19a42aa9460ac730c743ba84bf2c7a41c4b1c866cac7b0c743ba86692c7303fc014826107a20f6c1ff8ed088831104063475da0e256da0e8c0c7034607447ad92990eba0c741369629807255fe08283d88ebb0744abf80c70e22068c27e956b2c3622ac3ae95b70fb21554208866504ca00a42f1812d07a5586e0079619863e22baabfc1d10e22031c0d1957f063a3ea43ae8d46aaff074406392991eb6068cabf95b70aaa1994b0c88ab07a60f641498029025a00e40ab95caac3330bc6a3557faad6031a0e8c7970f22031c0d181d12a16041c007879f2afd1dce2c3858b0ee555fe18e950b01fe128c3ba84bd005209841e8840507fe55fa0e8c791018e128c3ba84c50822009c3cf932f2256199c0e8800f2c360c74b0c561b8d6e1abcaa08b8eac331c545ab81fd007156e613081aeaa672f14504cbbb166628245a44cd397a62ccc5a4830519a53a7e0de8b30846b08d41674b8f971e3a7aa71d10512d14efe04493be97bb0fcc78f4bc384c200a25d8c26d07b12c9ea9d800e84732ef4ac582390e56310c5448af515762c9c5988bc317a22f2c5b788371d852c9e6e48905175e1a145be4239977a562c5d88bb9176a2c9c5b38bb31746239c41b82df0472538a5c7d36b17b654cc5ee88c10df22b5465c8b8eab034a6401c4bfb9f0e2fec6e45547807207ec5ab4e9f97b62ee45c58ba31d3d421e08286b10cd53b469b58bd9178a2f4c5998b71179a573441b8ed096af560401c49a9a65e57d2469c7d72c762172063c1a30946031cb14961911ea242448788cb11a623544898915122e3abc26285e32a8e1ecc3cd962f025a56e42c18029135201145aa8b1d16ae282459a49a993523e0435e90872162055c9324f7f806e3dfab0cd6192b46031ab0cc0c70f365862100c20106b5586606387ad018e5864b1484a30eea1eccb0d916f17762d7c5ec8bd316664e7c5a4561b818e1eccb148bbb16be2f645e28bd32b9f2cccae78b70ac33031c3d99553018e58a43cd87ad09fa104425187752c324234b1c5619818e) (ReplayFast.packedGroup 6 0x3aa7cc5650ea553a6405852b0b4a157aa65d4631e7a54b2a63cadd15022b54544816d0c4e4dcc36b854528b506d60da87290bba395c08d8dcea8df16a431888bb1a2202a4a36946f11061ba2568c71715a151be45d95690c1a136c26b80a71116003a554cadf12962b545448aa8a8c3153c39554198a56157a9adc3fb26b54e1e31e85de9c2b1dd42518e15018d2aa69a08aa8a6731a3c8fb8900a5ab00140ec84d10ead4b2625587ff0e55482e0b586d69ad315b49054aab924a060c6b44805870620145538aab12c201ac80b8da7067148d603583f1067905260a48123030948862d486310dd148662f38645223d35d651784ac92e70e0c31086851e6a42744b0895d13b224e412c89729aab10bc1e84541837a1faa103c0a709ae003a030c5410e6e01846ba891d1aaa1c2c40882070e8a554c0e481c5286e14acaad4d558a8201846ba891d1aaa1eacaa94d558a820184411820719d203fc531956080c32f5c5e285410e6e2dc43d18bd300c21c2c40882070e8a2d7c0d8945718b236c2030c7ab16e21e8c5e98b3305be2f5c1c48bc5179a1bfc41b85410eea515c56d8adf157e2a644a591a910de389c61285490aca1f843f48207121e2d7cad5955307b6514c1838d550d8230ec247826f083a165c0308b849f0b143c7c28ad4a15f1ac433445418f5615043d18bc50eea2ccc5ec8b5f11d62f4c5eb8045060e0e0c1f4826f1876230c5c28ad500d6018c66e8d1311fe38e43fd85c9215e43a28f6c68f0d1a25628f0c70d0e1e569a8d3c099001d4646380875283f748d48c881fb2bed44fe89f8b189f1f050c7c75191834a48d2892c3e9060e0ee2466c7031199413e0ee904e9f1f04e406147378e6e031a2a0c775040e1f843d185411026242c08680ff1f1e0c5c8ad87ab224a0f6c5eb8fb92bae2b5456d8adf19ba344c55f894b178a2f645998b7117a6241447f8e7d05be53e42a3889f10de115c80e82b7107a47828add47b1ef144967a583d69f1f081c2a0890b10261e8c3d58bd701fe04343f087752a9e2b5456d8cdd1a262afc8928f8f17b22ccc5b8957916922f4c16f83f31c4a39f4210841f10de06e42b4854712cd4496a3d866d0f9e14cc1eb90d190ba46927ecc43100713e3e5ec92bf16e13e2e1ff829507a13e1655087be9ef30c5ca654bc1970a26a63428bae8fa303fc20a475daa9a3122103c0c70fa2081c385874512121d747bc8bc121c6101c014852b13512f0614e90e28ebb1c2c3d2887b15921f62103c7ab0eba1c3c386800f020e22b445487a30fa22424aa0890f1892247420286af0d62555cb0782068ebb1eac5eb87d1018e1d145e68bc50f462f4c41b86ff0eea2cccaab83831cea230c5cb8ad515b6344c5508abf153230943a984cf099a55041c181b111ea0eac38e8651187624244878b85123a0f6c20384050c2e2dc4668833d00520b7c035853b10de1fa43ae420787b2486410344ff863a0f6416784fe90bb0c7c99c47d1818e1e8c2a0870b10ba2f048ad87d12afa506242ec70b063a4c541368f1f0a5614c43ec81c70052217407f957d15dd2f067bc956a8fa3456c46985330a561f445e04f798a6612843eb858911a53c7e98a826d035e14c43ec82cb10b915063d183ab26d62f5c5ec8bcd178a2f4c41b86ff2b9a1dd47bc8cdd1542391478f8bdd0bf63e3c3e0811f0a8225844ec89e72356309454c8e0915b62af4461886f07060a9c1704f798eea2b5446183830f562cca7a3c4d709413c46334866701fe149c0144ef18bce4b542ef4c05980a003a772c6ef0a021bb2760c84d23d93a86abe8f10909714c442587d69cd710bca74494d886225326c0c8bb298e3ffa62fc1b312e70c240ec8972986714b401c4bfb9ffe22ba5d8c29d0829236601c81050cdd1f26ad595c48ebb258401089d9155629048d588070a361f2239acbcd2186334a291c8b327f913fe082803889f714cc00744b78dfe1d5a22cc16517fd08d68d38af2832b577c5eb40c7818e002c24c849b046a068c0ca86668347243c484866d225611641e392c8832b06543ae80c70932126c06482350346128c3ba84b3096e12d43cd9386896f126400584a3096a13ec3cd87750cda148c4918f8b11aa048c46c86f289631adca9342398b16216a0cac195096e031c24c866d01fe1d7424d80c9046a068c27f84b3096a1ecc251877509621e6c014823904ba0f6c1e883172af513fe24c912b0072162c39a84a30eea13fa39ac49b0f5258345d84195896e031c24c866d01fe44ac3ae849b019208d40d18bfb006e1af43d988b30e6a126c45795ff0962065260acb3d0d0a2ce25fdc0390b161ecc0068bb1062e22d41c9835b0f3608125d8c49b092e0034251877524421e9cabd44b7818e126489586af0072126c06481a3046a1ab433680ff0eba12dc2518775096a13fe9b5959c896f128c3ba89230e6a12dc3ce839d05da3b9427f44b7896e1cd424d84a30eea430c5ec8f8918862eec5e686f926d65834abd899f11623a8239dcf8320ee2caa39ac73b09720656a3d8195005112de491800b0c7e12dc2f1873504ba00a24a6c2f108f923567a38f8a91970c14541475d8f5a08d239ad47b1fb222ac1e84235818e126411a8666874b0be41c78476846b031c24c800b074a08d4336912b2b5d199645c91248a472d7c5ec84ff07c62dc227ec2f10071))) (q (q (ReplayFast.packedGroup 6 0x6d42a684a9062e1b4c3db851f100a105c55446d397ae2eec59986f723ba1dd4660854d0712230c56a8d1315122f343698c01202e257228fd4e929950fb65998bbb0eea0e0c28f88c715aa0fb44118b708a3f246430995710927178c4868e8912110fb648c8d1315c24c0c5af43018f620c021f5c04300d90e3644f950886032f640ca806117ae2ccc1808f7d16be147c0228bbb178a1bdc3ba86ad0d5e1ac449285a9172e00e4178887d071a0fac31e86f303062c6430f88c715aa2a2470a938687d72e5c5e28651170a55c486183eb118d0e361c6837716322d240c184352c410fae37b8ad515b62b4c56e8a8919ba290c54c8d4d09264b24a2d831507d612a448183ed25590c060308b3317b2065434b8bbb178a1bdc5eb87750a3e23dc5d789730b7e0c040de838323ba157c46187e10ffe2004a3d8ad515b62b4c0638a89153235343978f9919122e5c51f91611e763c52644c6b70d7258fa4b9c3ab00c22f145eb8b850d0a0e0c4b948f78a3e2ccc0308bd9032a2eec5eb8bc50eea1ab435786b10b522e5c01c887d11ee18f497981830706386c58c8c430c3e322247bcb3317762f143ba9571070632bc70d487d85e21f847c8884d2ae9147e0308b3317b2065434b8bbb178a1bdc5eb88610eea2dc4b1c914f071229fc56a8adb1512344c54c8e150926147c5d788f710fa2c6432283f3037a402c19e487d8c4e2b5c0b686890d1621f436a48f78d2e1bdc5c2957125921a1497286cf10fb309c52485990ad253e228fcbd71776453c56a8b7117b24e1c3568b9717761bdc5eb88610eea2e14ab88bbb15124b246898cb916662f5c1c48cc111ee174c95541958a3e208c0ca41b597762ccc0de8bc50dee2b54544872f09522b6c54c8b491ba20c1464985ca832b1ec40ca913f2aa506560ca851f124a4bfa0cad13f16be2f647be806117ae1dd45c28195175e1a140da4195a27e2d7c5ec8f7d0a3e018432887b1032915ce5c29201163106564928b8517762f1437b8bd70eea2ccc77285a903061ba443e8b190c620e345cb90c3118e2b5456d8ad315ba2a2465c8a4315323534964849306260fac0ca91ff0952019c96a895887d71bdc5218313062a2a24964868f12b228e491a89331f0e4aea0dace1715aa33748d687b1175e2e143ba8bd71c2e2b5466e8a8517762f1437b8a8925920fac4ac8a3111fa2b6c54c8cb915a6188459981b52c0a12a496a81d90626075469287210ae616b426852d5a0aa53fc499513f8a3e01845dd8bc50dee4b5489f535d870a2c6296acc492c824d1ca3d800f101a555a89fc7b1060125ce5dd877517ae385c56a8cdd1d021bdc54492c915b62a644a38ad30c424a543d88b33198247740de84a9256a25cc47c8cd090fb184c312913e8a3f01845dd92d50a3e2d7c1ed8bd713ea21f291ac4a90b8e290c18a83131265147e96a851f00c22f1491a851f25aa101c6248c351042031c7785235986a2084203840528863124007955717ae38dc5b8923528e62eba96ac51f11072434441890ea46b1dd45dd8bcd17ae230c56a8a891802344c5c28dcd0c421b4c343895d0f62405e5dd8b332a3606f425485d3202e0ce44e5c30b12711b4e5eb8621179a1dd44618ad515122eec6e68c0115ba2a0456d8a99128e344c65c86f710c243543d88b332a3606f4a8a84a9139648d437b8959184e4adc518893314921b4c35092d4939721043a985712a9d147e0308bbb2c722bcc28f89cb081d43c618e95b893972f641ed8dc9179a272c150949a93972f641ed8dc9179a4d1c624800f2a862676082866890fb1ec4599451fac722bcc50f8a0517b22dc40308bbb17ae1dd4b218f7d16be0f8c9a58dc90fc23e443ff88010a3e16fc33480e310fa2ebc542895912ba309c4e8897d13c638dc4fa830704de5384878825690fb21f4a60451f80c22eec5ec8b712c722bcc5af934b10021ffc7c883e31b92272c7be8bc517ae2e149ae868512b22ebc51c8b8516e21bdc3ba86510f622ccc8a7838915aa2b6c5698a99182635347538b4928de2e5c86186172406326418a83130a3e24cc25484cd1339590e030963915e62f645b8964115723e44604564198924d1c007826d063a38741eb815101fe3cfcaa1563980c22eecb1c8bd6ac7f550c01c800f04d62172b1ec31d07ad58e668187b1229d586e3978cb71c49584616283d2ac1f0c1c4d6540585e22134a025505921a4d944848d0f1d12049ca8254858dba060ca42560ba8f610c423e45cb9512344c2e58a428e371c6cb0c55ffa356150aafdc32d1aad57de45d838f2bbf4e5c42c800eabaf0f741bf8450aba70c1c5a955c590ba003a9cbc319272d49a645d92689f3314cc7288f98ab5f0c5c217959da8f6518aabdc32d0bb153de03894f6aaf317742ea806b1b9d5306a6086690cce14ac01480f901fa550c0075573a32a2562aa1c7191096550c01c54c1801a1c5ca605543909a222a7ccc7170a6612846f78f9890fb009c334934710fa550ca1d42638386098c15155618736060c240555d8e2e14cc56655578a564c52aa8c0ff0cdd553e97286cf184e159452486d2aa9b041c18f8c4919d60f64aa3c6b904d600e27d4c719063a3ea2a99d3151c3a14aca3d5531a2c212b2369cbff0b3205943694f478e2e14cc7a3526b917649aaa96c0130445157e406852b0b4a12f42af552780e2) (ReplayFast.packedGroup 6 0x4cc402e8a710bce2e12538c06318311a4e3fb95788bc301845dd8bc50dee06545e98bd700e223d43da87750ca21b043498cc1123a2c648f58b97070a187c4618ad515b62b4c56e8a891972344c55f8a991a9a263c70a9387170a430c03491cd25664a9c2f08bcd0fc620dc7138c251f3221bc08f82a9230208622f0c6c111ea1dd432885e10fc2205c0868f988d271b040308bbb178a1bdc0ca8bd317ae1ed4106877516e21a4c5e687e3106e38dca2b91db25d2547c8d78adb15a606dc2a28abf1532304c4378e2705ae12142b28597148e26f4518896503d248bc268469396e201845dd8bc50dee06545e98bd700e223d43ba86510f6e1a4c3f08817021a38dca2b91db15aa06fc5448e1528b64e1c5c28ffb0956018c18585b3004209bc52183dd13b91a4e5b880c7270e2e1471b8693163247a40348b5f07ba4cc2349cbd316e22f14063945715be252c5698c1315aa344c5448e37270e2e143608bbb11ea1dd432880b323d22d7c18383dd1b624204a2f933100c63fec60c87f7184e00844d18a710d260d4c5cb9267169236cc6eb9235826a05c28f5c6ad18f541be7b0906e9fc758bc2f345e1923a031c2f08fe2a3d3031c2f09478a35b143c336513f8c460df45448cb91a263c9463e8dab21aa3064888c8a520e93fee37b8ffa986f30dc4865017aab614acb174ffb98fa30643954f99870a230c56a8d13197201a431283ed1142228c8f443ed91862b5465c8a8923b61cac0df83ec9f1f178c7c385de92af255c5174f87a23e542a1f6c4ab183200841f690d49edf189c3128b769e1f4f8c2d5857f0fad3bc6132885c9ba3055c35e4cc18736005c48e81830c963b947fd86af0d624ca4a878038995f19142ef4acd83e208fa369c29d053208fa2f0c5a3283101c603081950f6a1dd45eb8bc517762f4c5ec86f70fea1b4c5d785e100e22c641c2862721f6476c8f98ad515b62b4c0d881bf16be2a2454c8c131a9a38fc70a8973113a227c9b58c8919262e5c566800f020e32bca3d852b0cd932be18f810710ba0f4c16284330eb9324e7a3800f020e55346758a7588663f62038c77500c206545eb8bbb17a62f645e286f70da62ebc3da85e111062e1432280711182569451f909b01421adc35c91f1007101c63ba8061032a2f5c5dd8bd317b22f1437b86d3175e1ed44418b850fea2b5456d8ad31512337454c8c131a9a38fc67d8e151af606c40df8b5f12e6227444f936b191229d45cb8a3f19322b34007803b020e0c7c038805b00fe02642fb8b490d4256f490b84cd18a60d1a566c7170a66128426385f30ea61a5c41a8acd293529d653a8f47001d322638c826d063a06bc0e981f10eaa2d24ade88350686105c6994a75820e0c7ca7b497399ba23fc19492da91071fd434286211c2e250ca888ad5113a32e466e85d7066624122f0c6d3175e06545e9806117762f643fa8bc50dee2f5c3ba8b711c6e515c1f991db15aa2b6c56981bf1512337454c8d4d1c7e385460492bf113a227c34286890d1609bc5c2895d184e017451685e1095a184c322862b090a57545cb85f31a4a0acc88846d397b206545e9806117762f145eb87b5041a1dd432886c111062304461861306ca29d4ad2838506da2c640c1801724ce038406f8b97009e0274a2a8b8500ea25cc54a8c8926d63df4af0842f00720bb423b86d328f532261b287f50dee32245798a8b19f606dc19289af0bda16e42db8d250ea624d441f9256991335ec8ca88ff11fa2d7c1ed83fb21fa10bc18b8f790a760f4423b828f0ee125ce3608bd317762f643fa8bc50dee1dd43288a891972337471f8cfb1c2a35ec0df8b5f191225ca53ac77513d338dc46149038c2e2e5a441c6c1032a2f4c0308bbb17b21fd45e286f717ae1ed410687750ca22b5456d8ad315ba2a2465c8cdd1a262afc54c8d4d131e38fc67d8e1511062e5c6bd81bf16be240c4b98447113a227c6448b19070a187c7978a75193227a45c2863d0bc2017488f826f25660f6c3538f791ede2d22644cb9717b20e6c0c1864b002e038406f804f19124e1c5c24c8980ba227c2df91ff1e0a01ec47d802504de456cade4aa992b2309c53989510d4e00547c7488380c22eec5e286f715aa2a2470a8bd9032a2f4c67d87751c7e2b4c6098cdd0d821fd45eb87b50ca21ab43188d7b037e2d7c4818973113e4dac7a38aa9163229d45c288830cd129d644f889d240223ec6ff49e994ea29e461389e90a8a21b49c58874955318c41cd8183002e499c07080df169256f402e807f2b760d14137951704da105c787497399ba23fc47e83fb0652152c8f590fc92072dc471b8c0907e64afc44f826f0a9604742e990fc91ef0cb43974883a23e178243ed56909ae57da402c8bb2bbd1b4e25e8ef08a3f00841f6ca710d250c0625e938685570db46dc42118e3206ba0dac5a30dd106563d88301104601845eb819506020fb45d78b330d2e2eec5e286f70eea2dc41c488c315aa2b6c5698add15be2a2454c8d4d131e2a044a58e15036a16fc2f388832056177c02e83db172e28fc3228b1902da4b2c56591270daa031405f814105560854108872f0eaa45842b4902f095906d60308bd7032a0c041f6955316e201845eb819506020fb45d78b3307121dd44618add15021a5cab88b8525ca2eec5e286f715aa2a2470a8d1311ea218466081bd23ba)) (q (ReplayFast.packedGroup 6 0x22d45c28b4b10124d1c425874109d20724285887f111a1f647f893ca96973a547be964d13522d2ab26caf321862f3437f89aeac0b2e14b028baeac8f1bfc5e649d79f4a1b5a1fac3f513ad590e1d0916aab3334146ec4c818ef63202146c28d17b153de3249646851b0a34772964d19b62d7c5dd8bc52c9a0a3445986330c1a01fcb218ee52b322f4c3fa8b4916e24d2c18694f715e559365dd8b5f2c9a2f12800c9230c9a4002b28c30d07d20dac737564d851a59444918ee519465932b28cbbb2ca22d7ab29c6670cd21044a908649002e3be4373850caca359445e24dd9861a0dc46ec5651851a1924b218ee52c9a22d4accc8e1072e5662b26cb970dee2e14b21964cac9f1044281849d0b0213a2b26c5ad11d63a54b25c9af15e659266bd87f517a5590e14696432c8f247c2d486e8ac871924146528183624a02b1cc64911c939c61b3836b16052c761868ac51d4d0a3658e828d178a2f64b228baf2b320e5c1d08e951ce10a365e28bd91dca2c745d7828d125a58e458e9643175d59161ce9552851b2f145ec8b1d2aa62d7cb21964516322e145e98bbb00d21fd418393ab051a0dac5a4564591663b9443ec63b11c10a3645986370c1a182443e80a909b60a32b21cb5f1efa2e145e98bbb172e1fd437b830727e1590632788e0ab4718dc8c6860c963b2c745d754f793f6375a738cb851713568c5b84b1d97b22e244598b1d1efa2d7c5c28b71060e1a146d68b19207618ec5a495550c1a01fc7384b89978a2f6458e8f7d16be2e145b88bbb21860c1c3428d9d0dee407a58ecee512422c741b2839d07260e7c5d78b89116618dc46d4b89a9ee2f643428b88963b2ebc58e8ee5124258e645988dc963b3b9433486672c4224844728b1d0c9e0be47708d6b090211fc09381510826346c14e8240ac432f643428b84ac1f0e84470560597b22dc4aefcb19060e36b2ad1cdad16314fb65c28b712aaa3fbc58c4b899d2a53dc022955927da32fc5804b1d99463a54472864f163a2eb45bb8b53164a2e2458583e92b9e295a58ece9529ee0114aac8b1d27da2c04ae78cbea9ef01145a64b07969e2dcc5c48b631fde2c1a772c06129ee568c48a890d12120a84aef840d02563b92aefc90d1992318433355a3ab46018286cd0d90ba9575648a8c7aa9ef53dc5e255cf86d20e0457f4ac195824b9aa7bc0610f4e01843d994f72b9e2f645af8bd317762ccc5a4836915d5573ea7b959900c2554cadcc649211956665e98bd916be573c5dd55758592082aab4c0352b314aee3fa92baaab72e145cb8a571631553e41b8bccaa87190c2ef551b8c7e177aa8bc52b0ccd3fd63268ff4a9ff067400754f78f5a0182a74c61716fd356630b8d5923fd538665c91cca997175c538c06b14e14726047806323914fc634293f0a1b70c3447583e32696106486d4827904e071c3a254c196c23834581546f8b0a14daa30cb6b06e62d02a21d0e30cd20a740938028a43348642ef49d788a2114c153813313ad50662a59460a71b268c0b84c1b8ff6306a9c5c6ff23d54d6602a86689f1b1bfc7c653318296055406f532d8cd21bac9f3817f23194b6e1c790b106b54b56179847690971c2c425512591d6449295dc30d07d24cb2956cf3f10953fae1f188eb19ba280c9a583b90fc23faa8f5c8ef2c1d2b9e1c18ae6a3d32e0c30b8b949ce7174c3974cc183021bba4eec39b08fd032638b8533019117860838e7310b9140604d800e832b0f6c201833700e30c1c5af4061832a2f4c0308bbb17ae2f143da820d0eea17845d78cc1088e14045e689dd170a01c475f91e916320e1497484a30bce447c03b8fe90cda002c96b51e98c8a37542ef84a30aba58dcac9882d062e10bc7c5407180e21dd403081950f6a08345e285e1175e3304223850113ba2e145eb80c7121e55042ef85e707b6191402e935d266127765e98bcd106e2eec3f18bd71c2e188456a8adb22362a2465c8abf1532405cad4886f184a12a414082e1031e27844f1893320ca4352280ccc1088e17845d7806117762f1437b819517a62f5c03888f50f6a08343ba86510f6e14043f08817021a27745c28fbd1632189c1c290fb1ac22b5456d81bf15122afc80b8e152056179c88f86691fd21af40988fa5235e21d441e8ecc93bb1bdc70b862115aa2b6c56f8d6115122afc54c81b7037e516c7fd84ab09520c2c2d98c270042290c4df89e31466277480b82e110de21d441e8fa501ce25ac046808b09a24e3280bca99157e20fc9b782a910dd140666085e100e2065406385010bce550480b45018bc206545eb8071170a140458c8069070a55048f450cf8fee433c4ac45019982018403881950f6a3f541cd8017018e556c4878025283211cc2809358a3d337a499850cfa54e0ce47ccd0550e521762778cfcb21090efe41f8863077e2ffa60fc2651de2307c0074cc18bc22ebc0308bbb178a1bdc0ca8bd317ae01c43da820d0eea2dc44978cc1179a1f8c41b8e3728ae4ba48ed951f235e2b5456d8ad315ba128c0d881b7037e074c2c785950b2632e46898abf1532304c4c7886f1c4e0b4416b84c7090a3e645c284ad205628ac5cb89bd12ca48bc0f44f99841a188486790bd1632005c11f8505072a18e45a4922f172d33065b88bbb178a1bdc5e98e3728ae2b545448e1512121f8440b8c3723b6516c0868b5f07ba) (ReplayFast.packedGroup 6 0x4c6e5af967d008a4c6c5ec89131e114c6e5ec804512264c6c9f49660ad0b0f741838d9b15c22bf2b41d0d51ff55a062ad85aaacff3e9436a567d96be2e145cb85ad2cbe2ebab3dc2f303924f32b3cc64b02f21bb2b3bc4bf005159d632585a91eb159ce4ac895d126626dc031833706760dec0e05671883a5722b2dc933134228acb2d8545095d59be03586870bad59b67e09669184e4194b35c06b0bad59a63fc81bf18f9599e02b8bd6a36b185c8da53118d9a4c429ccc37b27314c261c49308987b0c1461e54f182b253c2ad8c77f2b6157f638b95fc8cc316bc330496b861625aaa13c31b284d29b648e8a6ca56f1dec95b50cf8ff2433a85ec37d21793bc630a8ef0a62323ac98853998f0e4e62845c37d21152b061b38ac09a431dec69053098f0a4c22b19c6152c6552163709484a02f1ddc80b4bdd91ce2f72acfc14f2b3d56860a795a0ac3f587c2ef55db8c2e576a965c61b259552f645d94bca9e300cca784c298f9e30a2528c68714a150163719404a5b710dc96d4b57863a2d5aa77c8b929dd545637f9514aa231e0ca88466191d2198293fc62324fd4fce33893f2a7570c1c9d54dd7860a375a91fc37f247d25ae2d9896a840322e41004c5f8e06317a89bc307226d34f64758d3c980f22dc603550f871e543ab32c779118d50963879424a04322ec81054279176509a64ac8b719293e6e38c8f9aacc7111c73848278e1e209a6b4c53f1ad12fbe45c8beea92322d4a48542b806e50aa7e3c7091f8d584e1e39612a59f126496755a3984e25645ff95a31265597e183868511d6407c71c53cd87364f32b2dc5ad1b561b3c36b86a102dd596683584aeacab01ac34391feac9f2044833563380d61a1c85d55df8d4257560b286d0ab4720fc0f18754a88720f45ff4ee58dfe1de47e0945f193225644b28bfb9086079cab2499599ba36748d993ae90972024425428d807e095a02bcee5051a2fec4ca95d5288622ccaea86370c1a238433393e300ae1044848949501960d3e8c6866880af22cc385881122ce22bc02b834f03420c82a7ec3dd1c49510e146899525a22fec77295532bbe4ff61d0864f11c222a462088110e7e1d0425f9442932b0a3477293fd122a53f44ca965510f92656a7e8ee5132a22d4b194c418c9e199c9f1964e94371dfc5994995851a4ff448a891717f6194474a95ab172e2e145e28b5f179a2dc45d7954921862f4caaa8b490dfe0d9c1ee8c4123d6229c34f86a1149e286c50391f91b660eec3628994a9fb0a349fe8915122e2fecad58ee52cb2596c45986690cce568c287965f00fe4f9c02a81271ffe243c45787e1069e23843098b85178a2c645e68b71175e2f4c7c694fd24fd597e459965ea507131c94155a39166568ab30d5ab172e2d7c58c8b7121862d241868ac51bb1596614693fd122e2fecb2d88b30cd2199cb2c802327ce597e31b860cacb70a349fe8915122e2fecaef5659acae243c093840cacaf155c41656418b02142a103c8b50c6e18341038608ac670e64b2055df96be2e147f7cb9716322dc45d78fef17a521f6459887ca7fb31ec14653e992264d92996c91328612fee146891318f50fd619b91eb13d50a361fa88b3051a3b94aef863311c21834996834f014e2fea996c3f51166577c319860d051a3b9446d891f11c2336c9fe93e90e1622bc02b832103421d0c275932ca7d30d949f483a12c654fa65ec8e95170a2d7c58c95cd27d1577eaef96452bbe5294b2ac3a12aa5577e1fa8eeb051952965c28b7117b22d7caef8bae9bb716e46ed43f597b22e5c5af83f51dca0a34a528ca31efa248c87983072b0a2e12233c467048d594671c8d29239956165e296572ab152961fa828d294a2f645cb958516be3b94385900112465944251873f1216060432486ecab0b3df49fa8ee512465614b1cc39d2c714fd649193f4987b01a41b58c3ca94b2f645af8b97051a5294b2a83f51dca595e022870b175e2e14aa486851c722bcc529949d239a379c2518b1900ba1cfc485817d2817193ca0556559efa3a545cb8bc5170a55665d795cd179a1bfc9f854a587ea0a3477296551d2a1c2c404873f0e8206c49d084f9008a2c045a68b53294a556459a836b197d13e6490929b05f213e444c5651970a2d24b288b18acab2d7c772828d07ea59549d0c64f2741595602295179242339417c839d1152199c3348d6b1dc23a34240873f024e20aa1fac3f517b12d2e326965487eb2d7c5b883e91dca0a345a583f5172e595cb2c870b23924d5e1838b851ab62c628e4c8b50c9a4d5a1fad65716960a34b2d8b5f16e22f141fa8b96a1b71d040d88e2487eb3b9474a8651170a16b438583e91ab65974a8b87b71efa00445e991b11692555458c836723920fd43f08741039200a4334817f1e0a548478043f586ce0fa46bd93ab21b62bcc5768af900d626bc500894b0e060fd41dc565da3622c64326960eacb72d7cb2b9659972e2f145c285ad24e22f349c58aecacaf53dc5a55655874223925a5cb4b17b1265685d845100c626527f7c3dd060e16b430a816d00d20df47f78d9b2176107420d89eb13e6344c6a68a81143a3acc22b8bff05ba41924cac0f105ae26525a5cb4b1789356e034837d1cde356c9d5564dac764b143ee4b4b96be01145a5892d1e1258125a5c28d1dca0114b02864f0742005c78488e11152)))) (q (q (q (ReplayFast.packedGroup 6 0x38240ea89fb03be48bc3ac92e7083e0862876c0ff07b138fe9968bd29b4f4edc25187a92c86193c7848017115224b428688850e7d352e93e8b1898830c144d749d399ba4afa22ccbbb08b22dc2479c68710d705a4368445988b22e5a2b4c7b3188111665e28baf27fa2e1471f88bf174615a430a88f507561944599837b05be21ac50f8a7f157a274c3db84590d3e1a846a5883f17fe23cc6d387f70ff2218c8328e5fa416309a6d3c2df06f618543bb86f70b5a386c73e8a87151e1b0c36389ad198a115c1958de69a970b7c1bd877720c221cc3f086c71bd2115a22cc37b05be21ac53f81bd0b5a1ddc30a8a511a9620fc41e8da71c363f0cb348863184e116436a4da7950e2a446a689cf0be61d4410d4d4b94a20dec16f886b157a06f437b85ad0eee1854830907b10e6397c3fc8593099a309c4ac895113be352c4e38a5d152a4ad4111908517fe021c0094d4b9486464c6d3486b837a16b43bb86151516294c4e489ef1f864aacb36822300d24dc22b4cb8527fa15a471f88bf17460eac3288d4b143e29fc55e89d3277e08342d687770c2a2c64034837d02da43b434f86a110d620fc5ff8965129e0054062898b1ad32a2465c966c90d71a7c0b6837d0eee185483d8d690ff24f3c34383f110d54f3e350869f02da0df4034861512b2309c4b2895105ae005443980c50d8653844c54d6986fa1ddc436886f0d860b5c6b450ed96322a8c03f8089169222d418b83971bd63dec1ae82c903e2003c73dc43b0eb92a8e30a927f21da42124e9c777157a553c83d8aa30dee16b430a8bcd0fc6274a6a5c20d0c2a39ec9df8d4a9bd722d418b8dea9a97352c58c4e7b9c121bdc3bb86152a9e1d4c2638a8b0f66083437b8bcd1a961f8c58c8e7b002e193c9e753fd8ad22f4a9dfc7b32cc24ff2830d0611c3544fe0b686152bbe3e9403393bf1bcd35a60b68069227e1b444c5927f018a050ca5c4d4b94a626344f790bc94770b5c43749d390de21b416e82d70b26274c3508a511cbe258401084cd13b2290428d87c304aa46ac00087551a963fea4e9c593106e1ddc37b86150b5a2ffc7d289d3147601ac528966f184235a452787c318fe46ac61255f18c9e537e3d9960e91b314cc46c54cb8eee1bdc3a9907b099a12b271fcbd90ad22ebc5e28b85218655245b88bbb17a61a141f987f50eee24145798a8b14a638fca658cfa8ad322fc5d18569290b244c9814e87863e3d0c8db93d700b525c645a831706ba3a1c1b1456997b221845e28b85175e2dc45dd86f729be227c6d68b19290a2e145d7889f1b5a2c641f986852a92430c5cb8367217658ccaf88a7f15e6577c4828f930ad21ffc4ac869f12ca079c20f92e713f2344c8d983348ad3017437b86cf0da215240ae8971281615a42b28b330ef6397aaf8cb852a922ebc3428b972176294c4f7949d2aa329c419a54df970a2ebc34290c31b3a2bcc52989af24fa0c1458c948596920e6432788b50f5a2382956c5312aa24ab29abd36b170a2ebc8618bd916923e44342830527dd4d3629995f0a50b19243d388e4912b024444a51d18c922b3a8a3c685197233749a693b695f71c2c8a3437596922ccc58c967d03be0dd40448afa88d311a45274fef8f5a328a52dc7e31fdd27f652d89fd1bb13fbe3bb8ec31526382a5d1c36117ad11b61ca94de86c3599c5d1836116be11b47f78bc4a3630e743d988e49fdf1bdc4918bbb1abf19243d393e888db11b448a8909178a1bdc37f8d5b977620445e6446d978a1bdc5c288a30dea1abc358846d0c922e5c5b88bd917760f743d393571ab64eecb2e91b100223c2400b86e3265111b637f86f708d923566af803888db00e45dd8bcd1012357a1b0cbc516be599c5d18fef122a242448682a123a257ac96888231992595c2ae855b0d5e1924379836108da23943d994850cda13a400588d4a3a32454484890d05420f6c206812b025a2454324928521864742942c7e12b562dc44088bbb250a2ccc3d993e9a632236a8e8cb85060e26b445389eb13fe47449f4558591b6239445a83a2a7d30c1c5b890db16663fd47538b48a3a30c1ca0590daa2cb19248e84fefacce2e8c5ec86b10d5e3fbc5c293e92b0a45943d38bbaa2cb248c800963911d60fa418390c319da4592ac2c8eb060e430cb2553e99fde5a2c3d6931b8c9216a494d801926413fbe5c28fef172d4c6600888e4a1b72dc46cd8b189fdf16b41838bd907d223ac4d68aed13d635ec01c87e11abe57345e98b710fea366c5dd8b1927761e9c38590db1691357e48f87ad0b52357a7e8cb671b362c325d1d6671fa22f147f7931916be2e5c44d8fef0dee4c6c0228b85114659840228ba30f5256145ec531b8f5a011478dc921073a0be47af86bd02b23c6a5d1cbb9174659445864fef96be3fbc98d932d27d22ef298dc0452cc2581298cd5eb25a22ef27e8d66726362e5c5af8b851efe1a5cb47968d060e16b4a9b968725a2245cad58a4314ba421403f8fd1088a22d498c9552ad1f2e147bf869702b2055c7e8968dacc201127e8c3070b5a54dcb4392d1122e56ac5218a5d2cfa22d41c993191fa15a2e1cf864f244d5a1eb438baead13473458c568797b216b4b2f567d9632296c5a4531b96be599c98d8fef970a01147f796618c9e005c3d9857d0d7a055c0a68ef89fef0d9c7128337036e3fda98cc7b32631) (ReplayFast.packedGroup 6 0xd6c0078efb2a6610044854c4b9f222f6224acb85092a2eba54ec52b265d2a4e2d68d4e94c331944194a1b8a6638ba4ddc81d1d9d26260128023105d261e5e28b7117b22f4c5e68b4916665734aa7877f12db56c45498df292af1c2c409852b1c5d25563d38f06892b1a145ec44599896110a1a0c745018e1d02061cb97178a2ebc5b88b85117e2e8c22c80c3104e16b44aa896d17a60fcc3d08341060a12545798a5313de4edc71284a303624dc43a1936b0dea26ba24ac3f30d0a4afc48087e1092a2ae21a0c34115e6294c4ab496d917e2e8c22c80c3104e2f624aac83f107a553c5ec870b07e6255452989ef276e128c4ab8e25036243724abd27d18462c624aac68507e6185453f8af32bbe0d0495f8bff060a0d9c3fe87fb2c66309a413d32d17a6209caa740c381862dc2413c8110e161e9c413873e8187030c5d7478ba36e09c2110c2df1665030e5c280c315e61164110878b17b20fcc34292bf24b61f843d38bcd092b1c2c24a478b95e6308c3adcbd916320fcc3428dad113e2402110c22101862e1422c88bf174638fc3ad8b330efe2ccc16f8367060a0cfc30a8abd14fe287c2d68df310e61e2c58c837502da1b0c3a79375227d1e2e55e82df10e6163c6f987e10f4e193c3c58827897e51e23c5d42f0e7e1d1c14e8291104e1c34ae2475b94362af450f8c2316662c646f982df225e2b2a3a7c41f05ae115224ac3f30e821cfc25181b1276e32f4712434197b22d2434288b5062e36746a38ab8844308840618a7f143e2e1422c88bf17460d0458c874f02da0df4034820d0c2a16b438e88bf092a293c52c8d4d13223acc93f92b3018a01fc00a894f12aa259454e878b05ae115420b8b49116a33d23a7c16d06fa01a430a85ad01124a8c5518989182635343a785f8892b083438e84950d2e31245a48513916a0c5cb068c5d0e1a003a24ad1cd0d06325c2d686152cde05b41be80691546020c28980c512ae125472e91608a27262c4c48d131a9a45842578fdb145e0c2491e8020892b00544ab894f12a200142668701137a309c3ad83ef24a607a21a0cb8508b21ea40618af318460c141b3898714b2333c1a08bd907e61a1495f83351b3a1f840d8906715710d0622c80c318460d9c5c28305130e296466790750b5a18545278d4d182648bc63f8a5504421ea450f932d13761a7cb21864f277e22a45e6896d0dfe128c3a7875b0bf2079c1a08c5717fe490c24a8513184d1d3e3a785f1271126ee3d485f30bee131c03f8dea84432e1422c87a90c2a030c5798abd117e2e8c11089bb149e296463f8c131a9a333c8198c23060a0d9c917964320ea22a45308bd907e61a1495f8e3b1c4929862d688bf17460eac328932d277e2f4c5e686ff184a326462b81e718a6257c4b5899901e526ee45f8ba308b22e140618abd0442261c611498d916a0c5c1ad4987867e1ea430a85ad2c86193c454898d17b24cb44c3498d91ea369a110c20d0c2a2c64034837d02da08845278a5918fe2644667903324fe03140418015129e24cc38183090eaa063c7064221963205b41be8069041a185438e822114c2299454c89911c8d08866a58615041a1c7458c806906fa05b48e68c970d0626341108a9b131e031400a895712a2458483286c3050a2f4a110c16d06fa01a410686150e3a40cc4ab84af018a28bc4c589bb1a2608845a488b5062e0e5cb0686f50eaa074c1ad8fff087239ea4c6d32d17b108861be83051dea366c70683ef0381030e5b88baf1ade08843bf8b33170a35bc110886108b2030c4c68c229bd70e8400b864f1df245f428593dd097e00d42d54c23a7762d224c6c6150eea294c2d6833f2c86193c454898792da128cb02496d802e45f4286857b1b1616aa061cb850c2a35bc110877f1c12263452984590e3a22fc5d180c3163201a41be816d239a49fc64b80c50d0601fc4ab84cd091637ac3ad40c381862c62110cbaf170a35bc22c88bf17460eac328940b0e3a538458c85ad0c2a294cb378e09206627244b693cf04420dec16f81d50d06261c5618c230bb140ce26691909587253c4ac80130372088a4c3ce0913de1c7495584af27fa28bc185901d0041088670493cf03aa0b7c1bd85ad14be185452989c90e3a175486a92ab158624cc49d8165129e261c009809304424ae4819496d8b5a1854529966f13f61c74182922f2c1e1a0c4b685d900c6482ab07c61514a64354905d20b1665538630a8a531c122634034837d02da473493f8c97018a1a0c04192ab12ae07547ed540b88b22e14a7093bb08b22e146b788bf174653841d58b490b5a1854529966f13f61c743288305245e502c341896d2c0b176402e83a1002e598432786692a4203724b6ce091dea16b495585d3095e3f6c515808f12da264c079540b9c123bd42d6861514a61c742ea90d51bce4aac561805d02ba502aa70c20d0c2a38244c68a530e3a2c64034837d02da391e8e68c97018a1a0c9558957802a255c25740c382da185452f89fb131a16b4b318089249217e495c80c30d421d3c00a8349129e107c4b24ac3926628ac7ed96590b2a391c56153fd8e3a3f6c0ea8ef5279f4eec58d52ab899a122c3a94d6f970a11646b792ab08b135be5d78a530b5a4edc6a584a3279e23d49b58bcd0dfe26bc9dd8d6e9bd72d240e98deaa79f2f4c9b8c7a115f54aae71f8bd8a417)) (q (ReplayFast.packedGroup 6 0x14242ac85aa8317238c0c5955291c7238c0c584f9104e286a723cb5316ee2d9458583dd1b3533ae2e28336971326cc0e04a9b874221f250dcbaf27da2d7a471c18b2aa613e445986371979062e27c8637031517861cb8ede8317062c2f088e3130e062c49684f9116636ea4abc3051711238e2f0818b125a13e480a896d072e238a0c5c5e109f222cc0c5871b0c6e17840c58bbd09f222cc4ab8ceb1b721ae4055860f098e286c5de820d178a2e145b88bbb175e2f4c58c954f0eee1d4c54a8a9b1972344c4c78e2f8c4642f26dcc34f0c1933ae0c585e119d625b65e28b7117762f4c599896d179935fe6bf81a906c53476284849b27a933ae27c88b3197b0e5c8de4a5b862e10e49ef49578bc2062c5de84f912ae32f450dcbbb178a2dc45e98b4916662f34aa78a5a92db553ca79495789f2209e1d087b310f9125e1b38db88347110c1e8418b8346062c5c241a38c6e13e20c5c18b0e1e1c3445685e109f222cc00784970d6e1ae401c882710ba068c459870d0e1e003c08384970d6e22b404d805b1dd61e9c068932f1d1a4f8c848485d820e32f4053843900b60f4c03ec12d00f9209e27c88b30bc2062c386870f001e125c35b88ad0f523dcc1cb83a1265e4b5c083932f121e3a341ed84070e8e01f40d8805b00fe2dc45d78b491632389425ccd1d24fd125e9ac860c831713e431b818a83470e8c567418b89f217840c588b3115e0c7418f84b90d6e22cc457831f063a003c73a871d03461f8467480ff0cda3a348128775178a2dc45e98b491666356c413896c8347125c0d1890f0a4e30d225cc8b3001e182424e8666831713e431b818a892f1cfc48784b91869062e3d488b3115e0c7c18e8e751ee6236c00783a100f2217435c818b0156183c24b873f19d2241c987485d8c12183424e918d0cdd17865c28957075613e42f08e2f10ba1c5c38c8ceb001d21764ab85e111ea13e442e8a1b001e13e445993b2943713e471789570bc20eac50d8cbd2a7938fe9d9800e99d755340838ceb29aa54f2717c5e111ea24b427c8deb916618dc6ddc7b311b52176aa6810719d621746244d6f8582091a50dc8f5175e14cc50d93470cda12c407f826b0fbe0b346a583d106062e226a5c2a10829217635c803904d655f442e82a114c1178627c85e117b133d614e8ea0997b0c5c81d83991c321adca6a45e1916632f44568e8f020e2a7467583d72a8e178261bcc3712112a7654e8c34997b306c4574c219a360d7a60dc31d063e003c29980c91ca2205a4abcb85175e306c4ab892d09f222cc6a38303171222cc7f04c1b97b2255e4ab8ba3902251e22b4c4b90e7d13e60618b9686eb458c48040c39746030c27c882306ea15a45c28baf0b5a4dac5de8bd90d0a2d2418289ad149e5a2cb444569818615a427c4ba3970a2ebc2d684f918360dd40618823117e2e8c5ec868518422eec5998b49037a0da41828cbf2d162c62610c9210f5e0e7478d88dd268e22a4956949b0cd2203c1ff81052c7d306e061856992423fba27cc3750ad22ef460d958b178a2ebc5c28bd926d64fc427c868511fa2bcc5458bbb17a60cb43bb872c9837030c45f8ba312ab245c7b045ef96664f4458c456986ea030c9688baf170a2f6434285ad0c2a22fc5d183ab0bde2f145dd953d17a62d2418286f70eee1fd42b48b1900d20dac61c91cd184242ec34f86a114aa12ac1fd83f9202e259a2f7cbaf0d0a16b430a88b5085e0c5c1c98cf3131a3decace807f03a614ec5e28bbb17a61bdc3bb87f50bde133426789551666386c5438a8f188631fc6a68cc515ea4214b3790d5120a1a841fc95a292ab33cc2179397001e02647318b1907b6473469489048ad359842b444f98c2a1a146f38a5315e65772233c5310cd90dd606183752bd622fc5d1846712aa2e145d78bc517b24dac27c87a12d161a142d6830518361bd44d68a4f2d11306e182914713f22ccc58c83691b75255606187a11e364e84a8b44f9a1e62d22233c7a10e16212c9b888091d821d042338ac9137612d4a3d885d0072003c219953288cf1e8427c4375978a2e1406195eb06ea2ebc9b58bd92b9a5564342830511fa308c5798b1914a647321bacb85178a030c45f8ba312ae51ec385871d1a960dd423394631c3a0c0c18f8baf2a92003c34284830a6633d43f0890b27e223f407f870315e62bdc3378a5315021a5c9db90d50d9e15147ed446788ce0dd46a585ad018622fc5d18cbd082e10cc2188baf2a922f4c5a48b3300721a14182836903be15841a1949913f22bcc65c8a4311fa4d6c2fd90d50e021c0c60d4467917e2e8c385895508cd353e07f890a88cf119c6a543759a9616b445f8ba3018632f4385889f175e18545a48d4f1666077c6b788ab063a0c7c007853319ea242c07f866f0d2e0dd46d3c39f22d535be3858d6f04da369ca3d946307ae03fc48595f90051369e40995569adf32f45a48b3306d2227c385895728f6518c20b834313f232e49db84a30f4e40926a7c8bf17461c2c2338955863a0c7c007853319ea394448544678f521c2c06188bf1746119c13681c51e3e3dac485947b283d119e45f8ba3018632f45a48baf12ae51eca318433086200e4105853108ce1a5c3334467873a1ea43428c391632255400b84669a97030caf58bd899eb14cc7208f810fad32f638588b5085e0c5c1c98f7b20be) (ReplayFast.packedGroup 6 0x498a0f7c18b0c9232f403e843908764eec7fa91c9122a1dd401c86af0132562c9b58bc517a62dc45ec8b332a9e498a04cc8b51fdd01f61d5818b00fa02640f781fb08ca026403e818b03de07ec5a48b850d8219441068bc5172e2f4c5b88bbb17b22c643bb96630fea0fcc1828e6f0c32295c6a78ded09561a3c4f889f318862afc4c7966926922aa20f7c1ef006600dc04c807d0756062c104846504cf19243d9801716960e8499086e72651082604c807d0316245448689091e120f6c3f08bc516e22eec5a48b3306ce232a0f7c18b03de19241048857093600e4357859d1892099c007831d07520f4c0a486ea875352fc37542678b3a1354619858c8413062c0f781fb21da00e43578531189208240078e1d15de45ac98a420983161abc9a341ef813201f41d5818b03de11940c587b316961d7cb29409980fa062c3248cbd013225b418b88b504d63dec1ec81071f0107ee3248915121a101c61a85a3233902663248cbd062e22d404c849b00721abc624916283df1d7c0c240998c9232f418b88b51fea47241cc89150eea0d6c1ae849b040a3bec04c897103520f6c07f8d4b03f63b4203ec18b0c921e9c81d8bb100fa0064ac281ef006e4c8436f8c4904cd07be03e818b20761e9c0f785130412126c01c86af18920ea2289c49b0a264fdc62441ef8cd6062a03ecbb1031640ec3d38649197a301401980af03de0c7c083805b00fa38fa0f7cfff006600dc788800f03de07145ab4f11896a3c7c788869716e22f641f99132a1e316b49244c05831640ec3d3866b093600e43578c491ffe301490581c5131247343a18efb097e43c4014520b9d3a30128e6c9891a95301665a8c048cd743b401c86af0cd543b635888d8997b22d465e4bb1831640ec3d3920b09362ec401b923304ce002c18f81071c7e46dc1ec8415004a14dc8e642679ffe4aac18e826707a20f6487680ff1a961d02919c0370e1609ac91982cb247a4aac69ac31f1a6948f691e8e1ca55732d4812523384d61c2c699831f246548f618e90ed16ad48ce135870b1f521f7cadf902497631e9c9dd903b093608245d851bdabc200e25d8c0390d5e31241d4866b8a6219aa1d4cfff17620ea48de84b5097e1cf4919800ea37b1d0c8128ac923790ea639f8741096a2b241d44bb1a47a1d0c39f8989176148f625a84bf1862003c8768741246743c441750ed959243b45d8520ba7761e9c0c58649002e2d2c1d0920b00664ca43718c490162559a905d4b50416071477d92cd049147361e4866ca37b0c741e85191915622a49ec516b81fe352a8b1d60d015a0d8c0d48204a27f0a7c0e742bf857e225a899cb85172e2d246f68b18a1bb20243858ec0a17b03fc334498d9246423421783930dba11fc4c682bd00714246385826512161f72833c915186d40ee48a947698573c7c615873e99a7334c5e64d4f860a4ea2335d347189257d46a7866a92e30c5c1ec8267034a25c49b6898c9fdf0c5c7bd8fd89ed714c4a6a4f1f8e860a7c39f4f07860a0d9c1ba48d991b204146248aef001d2366019803511b113e61d08f72893704148574185922a24344848f61080e30d42ad8c610dde1ba4843864d0309062e27c849b0316591472e95529dbf01a419d4a978756119224dc4f91fde1ae435b86371ed63c7c783849b031622cca4b903b170a2ebc5de958b0e3600e42188a970eea236c470846f073e3b7c18e93e4952f4dac5e98bd90d0a23f45e28b3316922bccaa78a96a07718dc4598eeb1d32369c3d38edf11b60c7c0838039202b11bc71f4fef89f218dc78f8f0709360eac0c588b31b725a2c6d3846481a70c7c083803900b638fc09680d29ed7062c27c949709f2062c78f8f071fde3dac35c863709360eac4598e8f001e3b7c7a38da70946552a7f7c6371166182426b8fd99d1e55aa7c0ce8f001d3dae35c86b71fb2553278fc95503153c1e27c818b1d430e7472e4e9b86d6383273dc39d12421ebc46e4e5d916618dc8de449b831610bc72e8955062e0e4c27c8e190032263442c88b32c1a06a400782051ef6126c24f82bd05864dac1e883d907b63b8423f8921175e2e1431b82070a0a1a5c2c78bd92b1e1a1457b8a810d9e188c58c4e5d89f2062c459839319e602a421788591cf6296c9cb8039001e32062968666984322cc05083991842386242ec2ef03ea091a0c5c4f910ba062c64089131d353206a5295530f5e2a6a42ec85d031613e431b88b30f5a2384a428ea10746320472e959517b13976a4287ad0c6e22cc6bf86b70d72397474c800f0e1a3bbe25a90249d331c3c9d94e5d863e041c04d803900b601bc4158e3f17624cbc7468e989c7f58441eb4d7f8c1a182404d84d71ffe38fa640c4f90c6e22cc0c587ad11c2217475083a31cba3a3c6bf8eef001e0c7c083809b115e183c02d86f5098e01745e28b3316922eec0de8c809ddf1c5c29984b1109a48ca6bfd3e10c1a3d1c280485d89f218dc459818b0f5a238418b8e75292a3bbc42e8d1d0e36136c26b94d51afe181c33393e10a6e154c848485d862e1c34387885c9ddf0c5c27c88b31d1e3dec42ec207001e21742584ea1831613e45c28baf11661ebc31b8a9b1d3632f44898ea117b13b7e00780ab1ddd3a864ab8b489d1f0c748994e7b91660e5c52d84b09cc716c483c85dc9cbb22cc9b888e39a8e12d461845598a16))) (q (q (ReplayFast.packedGroup 6 0x6b44588c050d6e0b0c00785ff214e041c46d901511c130166028057057a1c5438981ad0ebb3dfc3ae4c0580ae1e6c15e81ad0d5e23544c689230d5a015c38a87131162400446e88db015e034c0074c0388861e2a46ac0570f36015c0d684fb11aa161c26f86bc91ab015c15e87110e2a1c4c0d682c3006e1d763ae800e85870b0c68d84610ed90b0e46a80390eda003c1618d3491ab08e416386f19a6a003a27dc057116206b415e86af0e221c5438988ad0c92236c48a800f0072041c232d32f1c7e25c429b42bd835a0af4358805708ca1e5427d86b91e360564082803311625834378884915de488a378c05709f6119415e8033035a1ac435c810502b21e5478d960d0de21a5c3b9831d1e860f6cb4591328ee700cc007831f0f151bc63ca88b1001a080c97c46e19b0e00e236ec85105e235e478e86e12c1511960d682bd09f60564082846515de1b74007831f2b3a14ac89546dd88ca14cc89582bc88cb06b415e815900ae1b74019803510b622c418e879b08c91b763788056857b015c3cd80570a26015c45881ad17620f2c01c8b4b1a6a0af413384fb001e300c24e89230ee611f436e88da8ee7015c458866d078e22ba27dc1ad00ae22c43b98795290a2ec427d800d063a361c01c810502b23d0c57789711bc113ee02b88b1035a1dcc3ca8bb1290a23544249059152e549407f84fb180a4bc227dc3cb09f600e246ac0570ee652140d68c49020a301400788d5093a44aa46ac057035a1dcc6248033020a1ae4a78948511621e5435887690ede080c336907111a93126458879517620f2c624800f00722d2c69a4c4991621e545d8800b0072300c42882bd123e1b6444b4bb18b0e162c3b4477380ae144c02b88b1176258643b98c49020a003c67c86f18f361dcc02b88b12c321bc40074c4980ae06b44589619115e3124632c79b00ad3126458800f1806099c48a849d121a584c3364bb180ae144c02b879b0ee6015c4588bb1115e0c7c00784d9096a2b4430c4c038d7a535c1334bb197621dcc0d680571162300c62486bd04ce0f2caa694d69893300c0d68105180a003c299912a980b055c0ac8e8698072ec43b981ad00ae22c430c8c0300663dfc5a583cb1a6a535a601c773035a00e435c94f112d91e2e3c583d889f7215413587df1a6a13ea5d8c05711621dcc0d686b10796099c01c8b4b1a6a4bc215ec2c1057a1daa36cc6d90dbe236a5a5c2c3058e1daa3b9c1ad00ae22c401b87730b0e162c3b4879d115e58349d24b27972e2d247ab8b1895832b045b8422f8c92142c11788e095832f4c5998ec317752aa65c29689172d2a5e132880f0fb126763b2889292e300947b348d591aa25b65e68bbb0df24d5a46ac795116235dc39f822710ee2372465c39f15c520c613083d689ff2dc48118b328797099c68d8c690ed506b627f81ad0796015a230c2cd10b50f2e45888af079619a20d6c4611892015c3ca88b1231606b401a8037109e35420d6c0570f2a22c40d68d87133a00e20d6cc4900ae1e5445886670cd204140d682668fa31374a23471b89c6300a378c4d90c31148e6188b268a270c74a9d446180ae11842898c810a451b9ea798bba8a27015c624918b00ae22c4289879b0c3219ae26c96008c331dbc3b482cb10b51636458879d03ee1dba291c05711625802289cc4900ae23649a3800f24b23ea227fc46100ad11963b581fd034a58a2230cc4923150d865e98bbb0fc62f32133c76f263e1da211dc00f036b136425a8ad0835b1274007418b8b0a16043b441858ed616243b7414b897e30d206ac0272935015e0c5807d11661ab43198057124640c48468db880af062c03e9449031601f43568057030a22cc319860d0a46035426d84d71fb2215c38d800f063a22bc0d681a92a4600e40a584390156209c4c3414b863a13fc1e883d905321f4206ac6ad0c6622cc74c8d7f040e36e203ec8bf06c2062c03e80d52d161eb498d86af27e903560c5807d12463d84324908d23620eac06a84650862248c3249285282a10c421984610b3a00e206ac18b00fa192484689232362255454b818b00fa248c32491b10f4e400446d80191156035435786b12642168c370947b08fa0f4415d803881ab192449187a711b622ac45491b1036a51ec33483d101fe2b240148f8b22cd01f60c5864900fa247c3d685a911b622d406a82bf0d62052c37840d584ce062c324807d0f5a247c46d88ab11ca51cc2d4851329ee1abc358932101aa1eb411d8039112e226416388311a960f42289c91f29ee1abc35888d5105603fc8b2812b07a5099e0c5864900fa1eb448f88db116a16a413394f70d620afe91882bf0885099e0c5864900fa1eb448f88e50b5243b4a7b86af2642099c06ad58501aa4592133c7ad047600e4426889683f71bfc3e041ef8efe37ca04cc6b1293501f61d5818b00fa026428981fb03de119448a890d121230d41e18c6483f7026403e8417031607ec1334513813201f420b818b2076144c5ec8bc517a62dc45a48b3307e60b7c0ef8ac08a27062c81d809900fa105c0f7826797b22e145cb8b7116922c641f98c3c8413434471f41ef8c92005c1d09331088600dc133409980fa062c324843b087232f40f780390d5e02644b641ef831607bc0fd8649197a22d41d4936b17b22f145e98b7116665734aa7820887530c5c6a342098efe) (ReplayFast.packedGroup 6 0x1cdc38e874904f54d8635b88b709be186213dcbe31d2a2e145a4955516e22ebc5af909715aa2b4c56f8d131406304c4a5827a9fff2f5c38e87491eb127f6ad58697170a2d24aaa8bcd16e22d7cab890c3172e00e41b99421061a27f490182a515aa2b4c56f8cb91826252c8fc8345011e02447ff4f59ab563a545f188c315aa2b4c56f8d131406304c4a58b492aaa2dc45af827b84f60d0a161cb410e121cdca3b892f0db61b7c36086ad0d5e1ac41618bd70eea2f8c3c486972ae2430c5cb8b33118a2b4c6a685f32cfa131c7ac42c397ae2d045e68be311862b4c6a68c1315b62afc56a8d1319721c7434b8651170a2d245b8957121862e5c182922f20ea0b0c3f387e90042147c517835322c212ba161c2c327b24cba161c6970be6131c01c82a50e9220d48698969146a134c3c884830eda07f416152fba5c221d27ffc8c315be252c5698d4d18262b6c55f8ad519721c1c38292fb127226844b4817110724f649ba93e48e6f541c49786db29ba587c261950b0e6e03fc7834b4197a62f645dd936117762f5c7ff8b410d822f343288b8516922dc4ab8942115aa344c1b987e30df20c149ea4b41925e24243f08b4117764d863c18bd6968324bc48683db2b0e4d845be8bc9168251845d98eb5060a4f429b0cbbb17ae1be45f18bed23b62b546898b85169229c49b04fff9ffe2f64b0f8e870db624ba7ffcfff17b24fd4467890d0bbe179c61a864118c244b29fad4dd0946561a7ffcbd9125e3ffa638c80f18e222429f6c29b054211f29f2c61727ca25649d2831112654f968fd91af0a9a153caed53e395aa484a9f0c9d904a948f63f28dcd247a3e0a9efc7f10fe625729ecd3491d6221b2905c7ab2415483e3fd920ea5df1bfc3aa84cd099e16b45fd8e4b25de227ca1a8421269d4bbe5508a4325de275451e95fea7ab41d41f64cb18ea632c4a1053d194e209ba4b3c5ad06da529c56a8ad3151232e46898d4d28be59547e092f12412259a4eec17713b94f3e18686f927dd289651285f8a78b207c44953bf8e121e343b45311894617727b7cf6f160a188458551ed9972344caa885d48d9b1b348f69310a61f20fc98753b7836253f29d9d3cd0417067410553a987f224129b6c6f90f064b4a98dc36d263541e618385ad118a480c56a87050e0e32e46898a0326da595434193a100c6176419b83e520f14e964ae895912724bec0479186a74324cc49c8959132e09341f280f107794db64628ad51972595456e8a81213a596c6f849958d0a26529acd1fd28014d5e1488270a5e3133c97852c591822b6c55f88370b5a1bfc5698d4d153232648198c2515aa48240f38c5717fe44546b492c485bb0b743f4886ea65f21bc43691fb25c14c6e1829202a61f079c9b7453d83f214f297dc9651266023c95c427b87ba36c4801827b07714bc634f9158a2071c540f98184a1db3dd45e790ed17693dd67ba9103165d4b365d2877d17513d367a68c76a4131a8490452c58d4225045ff8a2f2cb20d4c361828520c93b9618296551dc9392e26684cf1c96315c2fb52afa5c2309c1ef8450a55b1c24a4052ab85be54b2924c7110f3a13ea91ec4a90f0a4abc3f54f1b8b6616c48398939146613442c986cf050a1a0c4ae4e4b8b7222941b98f1b1c952b6656c8ad317cd37b66f68b52a4670f6c7124d358f3e34d2911c097278948661688456a39b221c15d87d8a2f72ca4461516b8c8a45ea8b3c1f722cb005c1215163872a005c42e41d185de07428aac017264143b63c38b2ca1a30e9c12050ab8f5652227ffd5071ffd429e3c887091e3d3d961cd8f64a0af32bc0cd4cc7998e230a737c16d06e24a8a3e2ce6f0f893ffe484890d1ffe0a84416503b8a961514367502397961be45dc44a189b2128280ac79f04813ffe25e8fef8aae3f6690c866c9f470aec96242eba68e199c334852b01f23cfc1754f8181120de48c389651ecf133c7d1419b833619a278ed47f07793c6e2108c529e231c3c0e387409e0f33a4014890f053a1d02633c3c918ce243a768cddd18b6516a761c2f504920a7c4494e879212243475f90aa9cdf226c3e14e65a91e2312151c2f308ee089c1514ded967a3a945b24de18fc6415c460471b8e261c6c01c4dbb82ee39926dcc3f304dd361e0fb853c9aff51ec1e84d6f95c232dc7294d4b89b2140a190c053064134d60fb876c9a3b12747bb4c818e2622ba0c4c1892651059e0b3855898bb0c6462e4c4987e63c1a602c64709f1300e47395ee931b376ca5b48d5951633ea0c4c1890252178a468c039263e35ba087d599021d1d7646885de8bff190c6dd44fb90aa4bea232c8b122a90afe48a88da845f22c40c284dd0b3a08ba15ec18b093a099a0d6c8550fbd034e02b81ad057a1c4c38a871101a604140ac877281a70afc0698057057a1c5438981ad0eba1adc8c58039087253ba15fc0d300ae17fc3ca81ad0d5e263427d40d380ae17fc3ca82bd0e2a06b445882bf08ca248473d88dd11b6462c46a86b70c06034a46ac6bd1efe080ca2e44658bfe521402b82bd0e221c5438988ad2316041c601803708c91b7638488b109be18dc68e860f11c2032c00c42bf80ae17fc3ca81ad123e0afc36e875e857f015c45881ad0bfe1e5436c891f0d5e0afc46a80391a6a0aec6bc48d580ae462c15e45ff80ae1e6c46a8057057a1c4438a8713115a)) (q (ReplayFast.packedGroup 6 0x300466e86f91d023724a0c832907f6290c4ae905121f9333638490d698cf185c56a8ad315ba32e46a68a811d56540436784a32505315e73b8d60989f16bc5d04b41922a24224ebc3a1245913be277860c9193068c916805689df027c01c41a3872e0e740d180d32aaa2dc45a48b8507422c645af83dd187a23245cb41a380222e141cb8b49060a0e8458c839d16e20d945d085af03462ebc15f8bd928720fcc33d8d9b2ab627ac27789ac83472e142d781a311b523265a4830516e22c645c288b301a62d7c1ee8d9b13d6304c6eb807f1a22286a277c8b3072e2d241d0839d06ca236c450889b060a2e1458c806916e2068c5d7891517b20fcc33d837483470c145b88b19170a1b040b68dad0ce202f43118bd9238232fc52c8cb912261a74667894b14fa2f4c83a874f1b7a275a061cbd316e205b43608bc516920dc40618bd7125e1df44648add131e4a8c0d180691709068ea3b88f5186e068a061cb7102da1b045a480890bd62f141b880c30c8645342ef85e31776128c25e805d0eee1bdc61a80bf121e262c3f0937c897312e403f8b5f16822dc41ee830716321b0402b8b8521b6344c50e8c4f09de286a627c8b11b9513be5b8837d02da2f4c8458457082e0b7c1ac81f9166512e65af830716822dc41ee84b9170a3af44898c4f172e35c445993071d262384b169637093213bc3d98ae529ea44d47ee4c4f96be2dc41ee8b1906fa05b4183861d29ca2d7c1838b7107ba12e48368b8489732dc458c84b921b52d0648b8ebd2916015a4c6cb4916be17ac1ee841913192b6636085eb17423ed433a8e348553063c154828103d6493c1704a579832176251bc1eb137e270c49a80310b6e1a7c26485f293fb22c4956498d964e2c644fd8a1f1ed123ce45588ad2b81215e1f982df246e11423e1c37d07e619ec52b47379af62cd21f6c1a7115622b40c2876b10aa1f2c161d12b007109ee2da9228842b1c247a441a397b22f4c10a81a31691085630985df0946566a0d1c27b18f619a433381a311e62f345dd8baf0f061f8c989911b15aa2b6c56e8a89157e263cad484a30bbe179c02e82c3269240ac3228b9716321a841bc8089254603043638de110ea20ec10a94b885872eec9898ad5151256a42518bcd0f0609ec63d86690cce068c479902b0585068e497863d270e178c7468555096658dc0928051006a00dc61a91a518ce068a167d1f7066d09ee5eb8bd307da09ec1678a6d17b10b3e5ec873707da09ec5a482cf0efa2f143e18b97170a56f49098ad31826353451b42cf859e2d223e1c7090f224d82167c697088e2f345d78b852ae256f4ad2830515aa2b6c5698add15422afc54c8c131a9a2a044c68a3710ae2f1437f8cf10eaa3bd43a98bfb258a2ccc0e98b970d721adc01c82ed059e1b3c36885930f9227f4a328dfe859f1bfc3438f1b28a256ac2189541059e1f84674824b01fe46b43e14a37860a55c45c28baf179a1c7422386970ca21c243c893611efe430c5cb8a15047217cc26387690eda22ac0e98343082e28dc5af84031e860f441e9932b1df61af40838f37241528de4779078942b430c9048b9693fb0c143e4912900d6045c137498d9a9a304c1828bcd106a553c41c883b178a1e4471e90c3172e48242f9894112be131c51b8a150eda134c0e98705068647ac21447c9826e04d41a2473787da1a5c39b9007178a553c3be8bcd0dfe2f9c56d8ad315ba2a646a6898f0ea61d54ade8b49179a2f1437f954f19e21df48168bc516923bd45cb8be5098240cc26786450bce315c58c967d00ba2634060473796920fb4ade830517ca1cdc3098ccc8e6f1c243c884c10e86313c2f343ed97ae2f6413d83ed0f922f4c5dd8737088e2f845de8bc516922f345d78b852ae2553c67887e31c2e32cc962911b1bc22b5456d859315122afc80b95a910de12a414082e11d92134239bcbd30b7e2f8434b8bc516922f345dd87372a9e2ebc5dd8b97147e2f9c56c8ad515b62b4c26784cd15122afc54c8d4d2b524dbc77a94cb18ae28ac6ed85f687db2f4c13d88f30d5a1b043288b49179a2eec5c29571172e56f4acd86f90fc61e0c989911b07da0c1456a8a71197247dc13748f3923a41ba3e4c27b0f922f4c4fe8b410d6e1ae434b8bcd17762ebc5c295710072446c70b81b115aa2b6c56e8a89157e2a0426f8dcd054a1f8c2238c011ca62ccc3cf82ed1a6a4f3441a8b1910de23cc78b4b418d2e2f6c4608ad515a62a2465c8d4d17b62d245e68bbb175e2e145cb95a922364214047965518311f265e987c913fb1e0c5dd47c98d2e2f345dd82c30e6f56f497484a320550b0e51f88c115aa2a246e284a30bbe2e5c5698d4d147e2b545448baf15ba2a046e2911b036e458481d85bf095a19145158ddb2cf909ee5eb8bd3168209ec5ec82c30efa2f12161c2c30d621abc35686c10ca22f145a48bcd16e22e5c37f954f1962508461d8ad515b62b4c4fe8b852ae22afc54c8c131a9a0eac16e92ee85871c7434b892f2a0e51dcad58bcd1d2a2f8c7ac88371186514437f8adb15ba1f245c28b4916e22ebcab88abf15322a042f58cb325ca3bd478d427b97a62f645a082c317ae3ffc38487370f1209ec35686af0d621d24ad58b85169255545e68b7116be55c45cb803906e60c344629203054a2b4c383870518260d0c1a281eb011e370213dd5ab0e12) (ReplayFast.packedGroup 6 0x50a6a09942ca84f060ca1350cf823e433aa13c64b1ec9509645c81f90f3245ca650c7e10fea32845ec4469a1862e5c2348aa8a83f2e1433d8ba0a83b14c435b8666a82b13747ca51738e2245caa05c8e1292a15f2868d16521a150065cb8baf147e49ea982c64b002e4c129fec93520e612142ec53f7870a2c0a9fac017213602846fe814d27b94f9645b853d225207e45f78c6902aa0d7c9ecc4e521614f5e3dc865a99ef0e6c67b53d58c361b429d9c7ab1a5d3f4649188e499db187c4624cb790ca115a5b3c633057d2d8e65b8b988883430c4d689eb08822d8c5b38b1e88830f7419a8fd12d0a11025b3cb6716c206f42d68ced29813f467e88b78a74f12cc2ef538f94a6379a9c0c5df0bc615743b8537d802e4e3a9bac62d09be1e6c730936f8afa15629b4c7f51ded413e3c38540a027226c44f8cd10e5a4cf419c811b05164e02563c8ed158d0dde5698c1303be0ddc56d8a990f021d54451834706860504380875903aa251c044808f043224cc809904ea6c31e4c384876ea657023c51b53138b5e23a43905307851e090a65fc6710b5e32fa982c5a90f62142a97bc2f90f623b5a95ec79925794bbe1839486973f190c5cf52c58b6a35ca951c02304ca511294fc81528394a0e2db87051485498646f88e10f5e24b2927c647002e3c241d08189006a00cc990888d2796082e1058248a46f18c426f860aa4530dcc84b520b813e026c370800ea3ef22dc303815704cd46c69308faaa34350fc3b74351a152433404f8c6e86970d441a58a031a26105c6d883dd060e06c41dc833704960174aec8715035d44a65f784e503f21e4c45b8709030a14f4a13800f0632299ca128d7c9c87390c70b4f73916a0e5c7b94f579742178cb1b85de99c3248c32491b098b733844614aad8f0e231c62d87ea90070324adb466199ba32e447485af248e23f42ea828b023615344ac8021145e2ab47ab832b0cc2200c5214f578006010439084ae8cc332e42ea854d21aa3d5c499456d91d2000c01f866122ae15b428e50e58aba332286bc63f0bc542fe12883b8a1134164424942d0fad3b66a2e803895b316d456c4e8b9f422f62301d4a10cd219b430185831ba1342e5c2867117411e563ca88b1123e4a7a60dc3d707a205449184b87882e0f44aaa4b7398362e1c5b94cfd8da22eba60dcb871db11aee85f8fb2816f0c1405b45ffa36e4f5c1e9443d96e22d249b18bd880ef18b445987b311c22a6c1cb90e500ee1304983407780ee4c1a05bc3dd211236ca03bc7b3153622cc31688e1072e17fc1b2912900ee323426380b709462f4c5dd8bc5179a1ddcaa78e8a816f22cc64684db1a16245460d86bb02a610f425e84b3122e02dc4a2cc3519f902de74a8d0b02a622cc5e98b71175e2d7caaa80b707ba435cafe8945143d306e25e8915122e18b445985e323421ae402e911f20e2306c74a8bd316e22ebc5af955507ba422486b4c1b983630d4a318e3f088501de3d98a9b116618b44708397096617fc48b912923ee524c278807700463a4c9d392e32b76510401982ff2956243c45787191d7d01de8fb93a70c5a01dc2f151f78c5a055ca2085e2a35b2f4c5b88baf16922d7caaa8dd71a0a435a8d2ceaf121d20c618e8830a34344b42f145ff916617fa894c7af1226410a88dc0890c3a49ea872d2f7260a31e26f7cad11bde5572690c7f726d125ee5a48bc503be4e221f3c1f9192902de25988af21622d241818b5f09822eec25185bf0c8643943ba87b30f362ccc5e281bd06d2077c37b910f1a4202dc8208a91002627e4667895127120cd419c897b007a0f9c03650e58c8612cc45790b106062d7c9f482bf11c2245c4898baf06ca2dc4aaa8bd307ba435c50f89ef21c9435e5b883dd227613fc845d5f1163141e60d8833ca0df06f43c287f5234134263cd87a7178a2eec0de8cfa8db327bc529837d01662e146a78d9b00d22d244528307067a22d45af81b101a62e8405e8baf0c9234245998019037a2eec3d382bf17b219ec55485db094614343a186d90e1e081a684c6491979087e1f7837d1b7a0cf40348b85292238945a440b7860a2a1c5488c13139e333c9c4821f016e0ce25cfc9211a1121ae33b886a970712142684b7596ea2e7c5d6867117053ffe35994289fbb344c5219193067a0c2c7e2c93307e22562401d1d70e0a200a7abd1930612200c761c707148527de7ab861d13ee39ba6c7c8b10f3a23724eec18b0a6d2676b3d967690ff2e1486185d88ecb091c12282f3039d16963848d2317de10dc63444f395aa2f5c240d5bd11890a8e26c84b50a0d025e0148ce91d9d01be00b839b1bc20be47e28d8f279a00e40bb806f00460a7c148829d03920a8c240933102aa246c49286450c72035c03d943d012e1d942798ec2812f141c43f809720b225b204bc8a90fb225b2037c01705f20e6c7e293cd03e616940bb8029039e01bca7f84d9096a141c04b89dd0902055409680d6812f2214666406f873601bc04b45a5804a009c2d281cf097e20ac4ce85069eb31c4c2504f498ef22f1278dc6f71ac13b261cd80172766091a75ec17d1e9d39de5c28bd71bea2e5a5c3c5af0b5a2e1a6f0c1f705da091a6e5caf314a6540a633c6710d32319a6e2c03700660bb41238d1b08ed3206640800e812f025c0bb8f009b830e14185805f067133c654487eb036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d7caaa830d1f563fac50e410190921e640ba889105ea00a40c58bd9284a2d245eb931d16e20dcc17782d1111e02645d788610e221f643eb85790072433407b8a3f17d22b5456f8d131296089408083d307b604b422b843d02da265458c8b850c8a488c2f4934d259d040638888490fae1f64455831f269a0402112c41707e611420c5c8490f3205d444882f5111e4c7404c94250e221d245eb87d70aa600a48668a3f044905d63cc88490e2205d440587d90fae08b48b9876903e61274007818b004e58647f8418b8f3205d4405871110921f643eb822d22e61da40f992fd031600e413d81d3284a2d245eb891b16e20dcc04c802925462d7c1868ea3219a27fc51f921084f712740078025004603d4a168ff1153a19a418f8f42845b026445b8a3f172e50945a48bd702ea246c5b8837310161c4442487d9175e1e643a48225045a2c6400b827b05ea4a8c1488b5f2aaa459418681d3194d09ee51f8b9710161f5c5eb80292a4a15542a98ba11f6a141c2da8df8845b2f5c1b9880b0fb2243c1499525174243e413d4225804a2e5c5a48b7106e62ebc1068f0b15aa2b4c56f8d13182635344a5922f121e0f6c61a8b5f0d76377c9299255265505d604c8baf284a2f5c49582250fc2202479f82eb115622dc51f817515aa12020bac79905f22f6465c8cdd1dee2e840ba962111fa24147be83db01fe0f5c78193cd155105d65cb879905f205d4a128b491f7a2c641bc808919da2b4c609822d09660d242f184ed2712074c95e434980ba01cc0968b27001e4eac20b8e1d16bd08b62f3805d164e4eac20b822c85d70264495879910921c443b484c722e6074c04c942516922f5ca0a8348844b1e6417c8099284a2d24424871117ae224c11281d305d61da4263857b069301bc8668b1915e22e5c1bc808919da485c56988a5240d0bae04c822503a60be44248799112605d4a128b490e222f5c45588b70fae2e5c2bc806f16320de40448ced15a6304c6a68349068e500420b830d174208b6ace8b5e844b0be4424879911261c4495e87d909ea13ac1218afb1e0505d64248711101a224c052c5530fad02663cc884917ae08940528099101a169c449409997ae089404c9425169224945b8891906e61e64052871125fa0bac3f0880f1e7e221442487691aa250a407c81750dca184c3759099045a2e5a07cc0f90cd90bae42488930dbe168401c82eb02031c4484440998b5222dc5cb8bd7044a24640529425169224945b8837317b21e6442488930fc23cfc407822d118a2b5466e934b16be040404c86e5918a2b5466e943d17b10406112891917b22f5c05288490f32224c4928b71284a2d241b988b7172e3cfc11688c515aa344c080803903ee434418283f31dd908b630986170c3e2e145df8b18820322dc5cb8b71284a1e6401b84430202187c58c84dd2ce9040679f87e1115650945a4837317b2231456a8cdd269657845af8ba128723d5447e83db0cf60f4c5c2812528750296a128b49124a2dc41b9891917b21e64388888d110e0bd417780a50dca0404014817502fe04ac091803908862c646ae8f5b172e2e842da861f011233b490b8ad3098e304c82c8ddf11560f4c5af410185de0bd4a128b4916e20dcc3cc88490e220094a928ba1045a22dc7a287d7172e2eec2aa85250b6a04042ef8039118a2e140bc8ad50cf6380c58c8cb919ba3e4c98980670082540c1879178845b1e64424871122e608b43eb85550a19029617782f510921c444448029014a3ce401c40a585ea212438888892a4a2e84014942516922dc41b98799014a4af43b584c7116e1f5c5cb85550b6a0404a1f9217002e471a080c6130c2e4712052c2f510921c444449525174200a417782d1284a2d245b8837317b21e640e981f3045a34143eb8b5f0aaa14a40078101063e1d9c3b480a50c261432052c00f118a2b5465c943f21320294306805b0c52017476a543f898e2e5c2da850d0c96471c90b47678ece141a76ad2451709222617a879910921c440128889006a1f5c76a822d2852504c9678506a10f19ec5c24ed5a8524af2444c2ef05a250945a48b7106e62f6401c888916be34140e9945c91130bbc01c8f5b28722e84a128443004a2f645b8879910921c447d490890fae22ac2c1852f001e03ec2ff86eb2876184c5c2867b1b3d0896a128b490f3221243888bd71daa0b4417c82f505de2dc41b9822b0052089401c8d5d0b422e5c44787e110162f644448ad515be33744a590870dde1abca1ed4391811421e5b8815d07e6115a444cced287a05fc58c42259daa0bd44248799045600a4a128b4917ae0be45b8837305a21c4411292bd0ed622aca1481750fae1f84405888917b246c45af86ef210e0f6c7a1543d918a184c37950878de6421c30994391ea908ae40685a7111d0896a128ed505f20bbc17a879910921c441158225045a50f440587d90fae223c4888ff10aa630d2a1ecbd716922dc41b981d3287a2fa456a8ad31a26304c6a6943f1e7e22240ba9441172e42643775441969210f49c4805d00fe022406b8b18a87f33745ec8131006a212438887d7111e154c0149429021a416445b907f28262e5c5dd8ba1287214d42da83051b3a46548c984830cfe4e92a1ec849287a16a4447543d8c263cfc44481750de534167d58d050d753b563cc88491da950bea3d843308f9) (q (ReplayFast.packedGroup 6 0x30ba053c5871db5013e3cc8bbb117250940fc8bcd0df23ce48588f5b06ca0e5c1ca838f17ae2c645b8815106c601fc0a7918b014e028c02a8b9718de187c3b684c7009e2d7cad5830707ba094c13990c30b6a2e847ab86692a0a1b6c2c386bc809f07e43cc8f39216222e40a88363284a3d6c1b28397072a2c640a7918b014631bc3b684c717ae029c5cb861f00aa013c38a807f0f1646dc17781cf048613dc27885e52186485a0a7d0b111720d8c03f8bd70ede1dac2638c6f0152053c0ab8b970c3e485c2da865684e728944d8425397ae3d145ec41519e7242c47ad838f16e20e5c5eb839506ca2eeca128bcd0df207e445c8799082e3dbc3b7876b030a4bf41e588351d72506c0a88b5f2b560c1c1ee834b140a094c6d8833721b606c402e8b852bb206bc13986f109ee13c42ef4253898e2f3437c89f113d62a9450083bb0772094c12682510aee195e3348ba08aef365c2dd86570cb215dc07285490f7d28161ee8307082e26bc4d68a0513d60ee46d88337049606c402e81af2bb10d2e1b2834a9edf105c79c90b11eb60e5c5eb838f16e20e5458c8365177650945e686f903f21e6438a945d1ede31bc01c94af05de10e45cb8b5f0c3e0f749658baf0b5235e444989190fc247cc5ec4f6f979a576421d815102b201745af8669060e0f745d0833713d647ac2da85af172e39845c24f5b83f21e6476294a102aa4f4c637871503f21e643b6945d00720bbc42e901509ea44fc4494f4598963d5279cc799117207e438992f89ca30e54a6c4d5b8c7e247c9f44c058e161cfc3a0964d15924b3c2c287d8863f00445dd8f3900222eec38587b70b7e30141cb839d16322d245b88e8f1a8e0c7c00784bb21ce1cfc31f8d711ab6242c5d78bd915b214cc7284f398e163a3c6a39025063e12ec0074ad99742187456c47db911e22442d092cf1f461f6a785d28d06724a9c19e830b07e245e2776c77b12ba411c8bc4ea386f606f43bd86f71512344c70d872f251a0ce42a684a9113e22947ee4e359166074c0ef8b49073202841af90b109ae2fca6fcc9151fe934e63128da915aa344c65c8069070a1e0c3fc8df91aae34e445290ce9bf301a41c292a70e52370419e811f22f1363e31e863121853416458879f072e237447086491259330e3bb883d29f221b2648c7b121a12a8e1868ac51f65299657989fb164d27de4298c90928b1f643ef85570a6913a61f9935289730e3c679421f887248ea0c4c2df0f0a086a0b3c39f1985030e3d98ed509722e1403b94910c864fa4489891709d22b940618017031200d40b385de818712e45c286430f6613a457293e9122e2dc44898bd329222d2403b8b971daa2ebc58c861d043e030c4c644e989722e14a488b490f66190c9f4891716e20d9c4898077172e3b545d783a100222c6404491ad0bbe178c25e84b300ba447c4fb84171289087e5d7816d172e022430e8367060a2e847da85b5223638d452e8a6514be19dc68989ff129629fc8c3922f043e59fa25cc7b31daa2ebc2df84b9072e0e841ce81a316922c645b8863700d22e5c4fb80892aaa2a8c0698fb4897316fc3d98ed5175e13a402b80d315c612e2274c5bf1cba430c3d98ed51d462ebc5d08fb50ce213a45b89277122e22d4784846889d316fc2238d8f00ae2e8472e8bc5172e1ecc76a8baf0ce2341475195f11e1222d44898b49060a0d9c274807f0bee29745328a5f158e27fc53f8bcd068a1b442258df889d3193c00b87b32ace3be400593dd006a13a42ac4d0597422ebc33885bf1a093b5648a8ea78c924fa26c7c5bf1b1e2b8c48a8baf238219c45d080d30971303660694a091af235c0d14ea38f66184caa481a31cb93a6e3bb96689d230f5c1e88151088537e61b38cb90bae344c18291ed1c4a2eec0d887a92c9d178645a85e09ad72a2465c96829a0b2e842d791c0998318fca5985e321ce588a653c5df0bc612f488f8a9da8f60f4a4cac40307a1256e1828e9a92372f145b88b4916663a9c5af48d184da58f2446c67521be3bda444c925198122163809036901f52d401988d08ecf130485546f183864c1cb1346e589b212cc28146df9626187c5c845558e2613942a9d6090d6613b6a9591f72c111206589862516fd0de67b7961686931c243c882eb9762099a149d67d172d0a4621983d08203535c96081011a3509ee3b5818510b5062e26f86108203056474840a591fa2f6204cc71117ae2124a128099014a1f844058bd902022d7cade818b02eb2b5466e8d7a820302940ba8099284a21243888bd7020209ecade818a84f71e6442482f9101a51ec4058bd91e7e1f845d794250e222b545698cdd18263bdc5d080ff04f635ac3e7806f07aa433420b8b2684f72f6477b822d8cda2e82080c0a5013250945a4820d16e204044058bd90fc22ebc404871110922eec5eb837303162b5466e8ad318263cfc0868861219a28fc18292bf252a3c4c344895a8203029479f880b0fc202643888849284a2d245eb8b7106e6062c56a8cdd0f3204045ec8baf1dee08967288ba082031c44424880b03162b7c4a58bd9101a1f843e781010a660fcc22884171f521bc20c5cbd7118a433451f4101975e2f5c5d0942d1dee416457988b71a0628fc46240a582ea50945a4879910921c445eb931d111e22445b882d106e6062c5ec8225014a0402112cb711692) (ReplayFast.packedGroup 6 0x1ab435886af007209ac33685330f9630c40a78d33043e54a41ed8d1b17a62f5c5cb95bd16923544007805b00fe02bc88094ad170935465ab81b1038a3ad43c48b329a3b2f5c3008d1d10222024673890b0fc22e146a88d4b17a655c45d7962115e6390c681877d0f1223145e28b332b7a4aa471b4d5181fe0f6c6a8815908ce00e467c814e9aa30f6c7a583d49a9712544824d3195de506c63a460199ce242c07f86009a3b20445ec46018cda3fa429987cf18620f64a948d4702b2178c30086bc99cf42f44854cbb8c2e16b465d92129937243c3a383db20f1321625a8d4a9903060c63dc64b0dd531a601c88531aa131863188ffe9843229431085d68b8f228444e88fd0b8e1caa5fcc78717f12d0645488ad06be06a49324b07822e047c9ea4a1b87b6443250cc3050dee0da43bd903e8c77077c1b4877b20910dbe1b7863a93db468c19e49dd86f640744f69286800f001c6ba4859860a06f485c463b87e60c1471946078f3642a4056809b8136462a301cd3106690c6e7188d9c820322c41cc863b21362fcc273831b02b204044568c208637216430141018c762fcc273909b02b23084634831906360402301d4d70c0e299a1e5c159079501de03b860293af1ecc5e98d09166526362ef85e32a1612f43b8485b8c864a6a11cc16b0da901663d9805910b60e8411c805510b60e7402c892d0c864fa242dc05910b6015432188e5125a177c2f184bd2a1612cc3b88051223e003c179801712db070c124485b80b218fc47288e1116a016442d951b2a16548486b863f223e25b433386e31df125b67468579002e590242dc6ad1536452a301c62d1166410c470858d873a24b2291c05517b10af6637876c8473435c7c3951a845f2dc46258c08820f191c4eb405980ae1e7402c864f119102b62328d1e80b3015c45880591cf6015402b879d01a6232432494a480b3015c3ce805500b202b4682810712d902b602c80570f3a02b4093c633119102b602a80d32949016602b80ad1d420162056c92319cd01661ce805900ae01544b6831b299a48b4948860280b3015c02c88b10f3a02b426c8f76815b015c02c8127015a462c11784d90b1908be02b879d231608bc42d4127801a462c3ce88b129ae148c2c6876f03f208e2056c05500b2015c8c5879d116213643b781f912d9016602b918b00aa1e7445880d30e76003c88181f314321dac42d84610066049c26f80ad14ce0162093c0570f3a041e32488c880b3562c5e68baf16be2eec8618b4917b258849e7405580fa041c02b88b101a6015402c89150c9a327c46f839f1d0d016602a810700ae22c406995f12aa50156093891518c20af4083805701a62634336912b0cce016402a8a1b13b90e5e1cb922c943722c43cd8c8516821af475693792815277608380d3143526366308127122a041c06982bd0016015c45889dd28de14dc2c185810cd2015430895530f3a1db40e981f92aaa2c1c64d898d16e127762ab91a4824f0af4005810700ae22c44848c7b0f1e1c246c18ce913ba049a63dcc6100fa041c0698e8698c3041c02b93b1122e339c4868c7b00323324630855d0ab644ac7098ce70fa24a7435e4bc7979a2f4c5dd8d7316650af6083805723160af445880d3178e39a44574bc7820e015c15e8bc72316049a5a8c9152539049e08380570f1e22c45a8866d2256199c0938bb1121a245435e4bc780fa0af45e38ebf1b8e243a5e3c2bd020e015c45880d31cd232040838057057a034c734953a96833dfc33342bd80fa041c02b88b116820af468e890f01a64ec47574b419a3a041c02b879d16822f1a68ec07d020e015c4588557057a1e743c7882d0542243448a8bc7820e2ece0699552857b0af468e918913b9148e2728f76857b161442d946f0066462c15e4107820e550a206c12d053a1032083c1072c6e41b2083c95516e22f3403e8bd30c86177ca8580ff020e391c5dd80c3166653ccaa784b30a462f1239dcdeb2b56034c3218deb26d656ac4aa8b7101a601f42ef85e30946542c02e80ff1c8e030c44f889b0e762f1c5d98b2b037a1e14397837b20b51cee44f8b3317a62eec1bd87e3037a1e1482d873a9c8f130c67494789bdb0f5c71f82709bd72f344768ba09b2f0dec60583f320de2bca3adcb1916e21d6c694cd291b5533565d78b8517422c645a48305197d326e59e83051ce2391c66a8dec91af37ac46b8e5c989f07cc64a42398472216c01a8e6696a31c2426f84651ff12d365a88b4d017a2c02552c51728e901f63d6807c93772e5c2da8ba092272eec5af8b7116662f147eb92ee888341444ae407d8186244c03e88dd1376343c486840b11b6193c31b8aa506ca4c0c405932d2b562eec5e68b5f0df21102552c913193601f606189bb1a1e244c4868e8908164c0c405932d20da22d474a88b1177a56ac459807d16e62a92220c3070881028e051800e985f313c5c24aa5914e27fc48d49bb92262422232c6370f36137c232858b09d90bf63d189ba851f0c5c23b82fd051e0f4217ec31705fa0aec1e84a2585e25432502c1830c961bca500d2a7251a3f1419e49b18e224c9a3b4d1a10ed11bc648e89108cb300641a5457791663ba446e863312590d2e9b7860884e718dc3d38e1309be38f42bf855884a71c3c0e542098e1239220d5c58b0d79054638588092009053e1048e3f0356))) (q (q (ReplayFast.packedGroup 6 0x33a4a598f112a4d2b3e051807b2b9527f632085e321ce549a4d5c6352135259e47793a0924f185c4b348cd8eee35a2441d68b249d215e45188cc902b1bdc66148138f06220a407d0b12c6102de1b380b68f871a1472146bb867e1aea3c7c77f180513a61be84e88ee7185497847718c3a39ba160c2c123991ce67918772843f1ddc987410b9c8230c207dc317043d03d6a6d90b0801f03ec007407b81ea003a028c051001d00ee01d800e8017002c03d40098012042a055c00901551cde1c391d48dc7136c31c860a8c032c4c5818afd20062c022f0c6251f6115de33895d48587005c5fa420b8d4a024488a40fd80b6242c0868815102220243f08267229a15dc07e8bd90f520b0c32683a1200247240bf801704150c6ea1c82ff97422d245c28b710cf60c141b3831a84174ca401982ff041652d2161c64919c23dcc5c28ba116922e5c58c8b71060a1f0a07ec2c316ea50e449685e117b223f45798a5f1e1203f2161cb750e3a111ca1c8bd911fa2e5c5c28fb5175e2bdc5408af314be294c5ba8b730c2a37c42fb86010586458481d8135095e05bc4d58a2e8c0350e45ba8b7317b223f45d78d29170915de4088bd91022016c8a6857704ce1f845ba87a9153650e447e8af314a62e145d08b19017a2eba2bbc2670f524534408880919b618cc0d185768b1b30c46a3426784ce156602d8ba1102250e43f0914d09ef4eec58c8bd9170a19ec1f68b7111fa0fcc27ac6d915e50fb69dd83931dd6369455442679022016ca1c87e104ce2f648a68bc517422ccc5a48b850cf60c141b488fd22d230fa161caf7150233f2133c41705861e9c1f682672002554a133c2c3082e1e9c1f682670c92554a1f6c8130e1651ec70e84f507da22ba133c7a7229a105c161826709ea554c491931889eb22ac48588130e1651ec70e83d3204a03ec65a42678f4e20443f0870b159e236c23782671c3a351c1f6ceef18610b0e404881100b61f848a68bd305862f64a1c8bc517422ccc5a48b71185e2e1433d877f060a31242109263083e4fbc031883d20d10b0e4048811229a2f4c02d943917b22e845998b4916e22e1433d836710ad0a4e07b8aee82eb1dfc73e40fd96e63ed4a9b829280b702bc0299553102a05d402d881310224bd407e81c5223103f6057817501fa242c039c00f00e643fa0dac8b920be44d4007417580b6204402980af2aee205440987e1016205d40da8bd516b62eac5c08b1507d20c1c6d6868500d259449128b6d17260e041b58b2f168a4bd42d29128836b1f8440880af02ea06d413342698d0a36aa133cbd904772d7c5c28b1916660e0403493aa836b2024408805300b608ec05787e102ea06d431b81fd17b108ee916858d193d07f65af9621170a2c64b288b96836b2d4c5d695d316162ddc6bd83e900d22bcc9d589ef06ca0e041b58edf27462c9459e81b117de13dc8c241af97ae061684988cb125905d60ba8053015e554a0bac0b100b62f5c45895f0829f13ec63440b190222f640578b5f0fc2204402988bf00b62054409870b008a4bd4058837923e64fac1bf88b903f24fdc27d8c69036a4b6a058c813102a204402d88bf00a6011497a88090162184c5ed80171c7a137c42985588163016c45f881100a60114409881525ea1f84404892712161c2c8f9836506da0dfc0a7817d01622d220a7cb371172348c0fc8017030a203a058c70b117216940fc950f1ca231a202dc8111012014c057890b0fc2016c0588bd3178a1f843be8bd916be2ebcb108b8507d2390a058c0b117b22d7c6bd8af31a063ef40a7900717cd053e5d290fb161d02c65e88ba916b235ec5798d0321f63ef4589405b80b6015c5eb405ba29a2f5a029cc3b10122f4c0298bd70162016c40880af178a1f843be8b5f17b22e145cb817528a902c648595e50d5a02c43348533222d048e2b287588163014c02d8815015e242c409881110121f8438595e50d5a5784a0987cf0cd200e43b881230162053c4558e4d035e0714b1541af97b22f5c7db81ae829f1ab4334814f231a18d430486eb09ea567c1b28bd917ae2f940d7cf7d170a2f4c5af8bc523e60fa49d5877d0b9e316a0a7c6310c1902c638583192781016e4088053102a02bc48588130e16016c61d814f0a621f3c3e5823b01621ab460340b1807207f400487e1255a22ac45c81af0162071439c8bd917ae2e143b68b971f6e16b430b84c704ce231490b869715aa19a466e877102461cdc0448b190c961bac27a80d88477053c40a9412829f016c385814f2bc20b0a0a7c2690359016e61d805a81fb14cc25d8fe280b708ecaf0890b01fa014c33687cb0e161e4407e86690d6200e43568697029e22ac45c82670eda07dc8128bd7170a2e5c7db84a30b5a185c909910115aa01fc65c908f00b5099e2638b97170a2f5cade8078829f00e482f82671b0e131c5eb8b85172e3edc03cc5ad0c2e354c9094053902a02bc48588110e1601e400480fd0cd2330402b88b1115e4a7402989230dc6103c0974079902a1c2c03c800f268e14cc3af8cc100ae22c43c78b4b035901e603c881510261c2c3b890d700ae22c43c783ed115d01e640a890b0cda5784a0987cb0072053c02b847500f2435a0a7c1fd13f901e68a68078815f205448580ff015e034c300847521ae330403992e311a102be6738697121603fc404870b1a3a) (ReplayFast.packedGroup 6 0x23d45f588b117c620d44658b71176645341188829039a554a465c3870dba080c5f5873b17422d245e6898d1b4a16d447a8749125a0c3c465861d1631263634c85b50e924bb45798a5f131a232caa4967c931b16d45b08615061d1b76223838711ea2fac5f1898d125a369436e80d30c9e52924c6c387088e23d41018beb17c626ec7da8fa1125a369436e864f23810e1e291898d04062fac4588be3175e2f647da8ca51c522dc458c8387170a342c8e9438797c62fac4588ca516e2030c5998e2916320e1c5e982df00322ebc5e6820304a62eec72981bd1ade2a445af89cf12960c5c0c48acb05b6074c1ed8417278d263610189bb17b226345e9873b179a2d240618bbb16661be43f1878510b126365f588b1106a1c247fc84d901861ef6b0095528623456493c8a5c861f1a6477b87bd111a2bcc188830f14be12342f9451392ca48f496e439f873235a2118c39f1ad1080e5f58be3040608c41cf834a8407080c118cbe317d622c4708420384062fac5f188350a2608c468f8c7916ee3932118cbe317d6080c2898633106a068c11846dd9162236a289c92d2129080e2898beb17c620d44588b670186347c10186dc8a27181c5f542318dba347a101c01926e907366d28ae508c6190c4588513039a263411882030ed622b46534beb97a62fa6aa78bc497c72f4caa7879b17892f0645a83171ef622d4b0691352ada56d407d866d1fd200e4a118b8e8dc70c5c0508e1924ca2d0413694d50dc6506c2c187de97633eb45af462d8c5a18cc5e04ba990921f625a9c71d117e3e7c3bc809917892d36223871d118237745f4914f0f062f145a4804f17a52d0e5a18e3f24dd2d0e0828c4c9677147c8da43b787f20edc8cf46d3843a00e496a81f50da52c263cf8d8c850321b443a8281055a3c5a300c5b525a50a360368001051915ee35186a512d1094e26087a70c861434284857b04a513ce3cf8d2288cb2d2ca03889287971fe460843498d3619cc2c886ce834f22fc1d38be307560d2456a8ad315be069c6898c13129636c4aaa8b49008a1aec0d895d703a60b4480a806104810d2645f8e651186184c1bc8af10692189c5898bed17ca2c321a4c775259a2ea463c8e6109be22dc5f5815705d5069e1ee8be307563a5456a8add15be344c540894b1b620cdc0d38b3b15fe2cf45a180650c4e3da4841816d0836115c6de8fa50daa1b5c34d867325c1069e56a8d131b6206c45f18ad318260eac74a83dd066e2b7c4a588bf074e10646eb8db31d4a575c01e8115016a074c1688b091626180447882410f3e1eacab18b0d0dee514c44285af1fed02ae26f80aa82ab009c41293c281571c2445b87910ede1da40d281a71f560d246038611231a02ac0aa804507b22d7a1a4cfab0e1222dc3c8876f0ed2069c0d28d891c7a11945d8834909620f2c27686b502a6184c315804509e632e41ec8b4d16a53eae45b90a90c72027c1a496089bdb034c5af481f8e861d1c387870d1056207c200800f1bd9365e5ec8b7117762f4c6cb8b329f472f645dd8b49273e2f4a7c9c92320613e1e38896029eef1a044ae478f8fca1e3a7b7c83f28853a36af28eeb1d193d5e38995a68f7b19d42da888d0f7a4fba7a5c56f1089021e2da86a5010e17da7a2c67b0cc13ce635994169e6722ec35a93169e5b1d5c15a87529e234cd448040c7818e546a700d52701b92c1e26b84b322d50ece31c801722c638040bb909b0afa00e2023c6990cea2b545698add19ba35345408901051628a430d85b50bee2c1c9ea8a430cbe04d40238959076653aa77cc92505f216a4a074eef8d023cca738c8b71ce13bae2c385810ccd340609a8d009dd331bc68d876c9db722447ae885e9d870c3c7614ea1872a3a8204dc8b72a56182404f809b05d5139e27284e7116e482a756cc6f11253a860508c0d27b25282744c64b25e539f617b80289cf7185c5f44e718c52139c3044e5f8d9e1b442a48dbe877f20f44318e5f077d39be3ff867f11f939a69e9835a9ccf230466f935a9cbb18d45f94e51860a0db41fd8f2d18b5392632085e89c8f1bdc5448cdd148633ec19488fe99ef060c4928cf69c870fcc9234e418e4a479a719d1ff0baa43548d14e318c3e3d52714c39915c5384e3cd88b11c523f926f5c3931fa1371e7988ab6869722c431b909509be248c1a58019073a48b26d6ceeb04e60e7400c41b58e2206d266cc63f19b136963218fe4833b06740e540ad8f3602b26c3c5d9277a0302643c4df0d5a58223d0c7a71a5d16ae3d08c8684a71304b4085ab1a5e1d1c01382529b0718b47744d75922a18fc6b9c5df121a439448445638d3219ec2b1936882cf193c0b34d698c8e23826a9d0b11a8d08d611a8c08972706dc5c991929aa3060c1c8847e9a5339344868909025a205a68ec89d113650649bb42cf913e01ac1674cfd83f222e407a836299cf15d41568964998714a4a1b456d8b5e23a432f865b0ada03bc016851c99830e3c23c4cb58d6a027c91b40678d1e019c7014c0b83fe028a601c7f907de06fc8cf8c1097eb0dfc5edcbed19be302a0a6c14d007116962d293508cc332e4330924497a301fc93d4bab872a18e49fa4ba58616018c19c4b93913a228445285ca967f2cfc3c18b4296ef1c4c38a95ba96e71f143e3883b1072538a580c30d127224d44b49519217d2bf62f1807521ce)) (q (ReplayFast.packedGroup 6 0x115c21e8305245e045411d938c839b05bc0638af316e22f641f986d916320164324813302de430c5e680c715e61cec65e95f1219607f20b7c05917b22f345e987e5018e2bcc545873b0c7e05bc5b883f3039a32f45a4830506ce489402e90d6839b2f645e9863f02de45346cb416f99c2248c5998d0927d104ce02c8bcd018e2bcc4f78a8b0e7604cc5ec816f13ae336a0b7cbd317b205bc58c863316e20df40e68cbd087a0174749420397322f120e6cc3b1b2d05be45990f72be2181c5b88b330f1e2f12099c0590c6622cc5e68bd317b21f940638af315161cec0998ba102de07345dd84f909ee369c0558986839b18cc4598bd31ca6537c599416f97a62f643f28a5315162c640b78bbb1ca62ccc6708b7107e61b620b7cb8517b219ec6af91d109ee073449183a2826718cc643805680b3031c5768bcd0e7604cc59987b302de01dca48914d16922eec02c83050df226ec4d6416f82662ccc5d780c715e6294c5c2849502de073402c8ba1017a422a0fecc41169107363d9964311ae2aa20b7cb85175e2f345e98bd90fca1cec45a88b321922d245cb86ff060a4fc2099cbcd17a6031c5798e0914a62a2c39d820d1ca62eec8a68133116a22cc39a90c88267453424a8b85175e2f640998b71125a49f47f08b1882672f4c3f283ed1b4e2d2455495b11b5a2f12068c20701a1031e0e681fd17b22f345dd8bd302de2e14099863f17ba2dc48b789231692080c58c836b018e237c1ce8b33291a4a74a9e40c7839a07f4414816f170a04cc31f8bd917a62f345ee8b7112464fa4063916f0e7622c44598bc513761ecc6694203839a07f4414816f170a04cc31f8bd917a62f345ee8b7112464fa4063916f16920c1439d8f9313761ecc5e341fd839a05bc5c28133122a35d4a8d88cf1d0d07360b7844c826705bc5c2914d179a2f4c0b780d117b21f945d78b8502661cec5dd93691d022e84345868900b22ccc3c286430bbe128c7c18a8715122a7c55d8c6b18e6457caf1886d0a1e2584010859313b2290428d800504f20eacb1640d1970a07340fe80d101862cca068cbcd178a015409980d1137608343238bcd0266080c5e98b7104e60e1a068cbc517a63e5c5b8825301a22eec139c7e320c103463d384c11b060344a2c425396e208345e982530dcd07f65c281cd178a030c59981fd018600645e98b330efe2f34099825317761f8cad68e1a83fb07345e2805517422e145e68bd3041a0b7c5b881fd0b6a190c101cfa7062107f65e28b851ae23e9c5a495b1152a28641c341cd970a2f3409981cd01862f4c5998b710c862f9437341cd922e36920b7cbcd02de07340fe8203040f16fc617873b04e62f14061820717760b6c48b8ca319a50b6e5e68bd30fc62f14599813320c22dc2103c0c304e616fc5d78d0b185e081c7da95eb0a264eec8e0420781862ccc5e28baf0b7e2f4c459830f16e20b7c28993bb163247046d5869714b2081c4c8894b063249fc56582db00fe0f6c1ee841716be3bec1b14513978a0c4639d8cd2861f1cec6528cd284e704cc5e98bcd0b7e30bc5d78d0b061e2eec38488b1018657ac289864f27762b8c1888e3d04e6137c06586190b16182a188c709116216fc5d78d0b172e55247da95531d3240943b484a3098e0c42289cbaf1a1630bc00c91c104e63ed2187c8b1175e030c5998e5329e62a3c5b88cc502ce36ac58c4203975e2f4c9998bd883fb05bc5d78bcd17a64ccc29141cd8b7e31945e6816f0f4e2eec5e987e3175e16fc099873b185e4bb45ec87b3039a1e6c6698bc4839b22d42df8baf1a1630bc5dd8bd30fc61e6c5e28b3317762ebc70d8a8f1512331455d8dab1632059c560416f8b7e05bc2918bd9174230bc76a87a7177604cc5e981cd179a1f8c5b8873b0f361ecc5e28b3319a6386c1bd81bd1bf22a1c5488b19153e333c0349289174a146428a8a00839b24545e68bd30e760734af58bbb0fc607f20e6c7752bd61ecc5e68bbb0df22f4c3f1873b166656e40e641fd8df233843248b3311ca1e141c981cd90b22d220b7cbcd17a61f9447a85bf0e7623f433d8ba100ae034c9388923253904ce099873b17a6080c5e6883b107205bc0e681fd061e2dc21c3d14d17750c3e5cb87e517ba0fcc182836715e648944fd805d245e2ffc86b823ba1862e1449b89ae83fb080c09981cd17d622c45f1873b19b2248c861830519c2357c5e341cd82662fac4588be3169207341c9892311b907360b78bcd17d62f4c39d8b71169223d45ee83f315e634146cb8c23229a1b6458c416f82662fac5a88bd88267080c5cb8beb17c620d41c388f502662ebc0b78b49039a24b46d28f0912ae2e120e6c83517c62fac1c388f5026605bc5a495cd179a2ebc10188b10e921cec1ce8ae5218655241878ba101a601646d381fc82df34140fc80f526a21db426e821c82670e1cae68baf17a62fac10183870dba2ccc39d81cd179a23d441d88391196430c5b88495014a2e14aa48af315da2bdc73c8a8b14a6297c5118a810946379c09980d30a261a844af89a70bea163c36b811502de02cc11d45f5872622c4a2387d109b20874858820106b60d7460580388a270e4c45886cf0b1e511c3e884c709b208742fa90b1144d04ce73c883910762e847da888d27e640ec32f86d10a32219c01f81110266144a465c8f50c86384a0e6c3870dba) (ReplayFast.packedGroup 6 0x2e5caa48fb52c2a2944255822f1c362a0c6b58a8f07de271c66290d51dd908be16f81bd0ff23484613898112a2004c11189c7138a273465c8d4d1502435493d95df0125085e59982df113e2eec3bd81bd169228240ef8c630956086c4ee89c7139a2a247518a811c3617441df416786d20dec1c08b4916e22c6445a816683af2ccc0088bbb018e04045ec807d17a6015c6178baf1a162e145e281d700e20c2c1848217138e08bc4aa8b70845f2e1437b877b037a0b7c0c4822304622a3425584a9045e24cc4f9921f1b4108c65c28baf0c2655243118e35163108be2548f0b1266487a10bc1bd1512344c70d910f1f863a6c65084a922f22dc40358a0083af2ccc5dd80c7170a015c617801102022f6403e8bd303ae22d402a8baf1a1617bc1cc816716e230bc5d78d0b170a17bc59981d7178a1bdc3bd81bd2aa626b42e586e3150e29ec4e28a5d152a2e5caa48fb51c363a6c95a8c991cbd075e5e286f70ef606f45a48133060a077c2e58859138a086c54a88651c1504065d780571a162e845c28bc50ef606f447a81cd02022dc40ed8bd303ae5a2c1b2839319a9076e139936883af2f143bd8b85175e015c68588f5039a04045b88c2f17421bdc0de968b244e2c64309863707024ee403480bd151a2e5c7da830b1526293c52a8a5914a612ac2548ebb099e31fc6a68c43128e264495992b6820306f41bd83f31b3a08d43018af310020c2c18489ef13da4c02063cb33177606f40088baf0e9208c45b8837b03ae01f45ec83f303b62e1424a81cd06de180c6ce955316922294185830915e62bb4069875b14be288c5d08101172e55247da80c683b708c45b881d700fa2f641f98b3306f62eec0de864303b61cec5e68c4b045e1be45798a8b13de1cc4710833c83b71e6c45881d720b2136438880110f79075e3cd88b10022015438881d715ca22bc0ed804516be3a3c61884d90ed1076e10b834d25f1075e02a8711015a2e14118801117a62ccc5b8837b177606f45d78b972a92430c15f80b31c522d24182955301a62e847da8d0b14a2076c52989c913de43547558189203a075c8bc41db96e229441828b3305be0dec0de8a1f14fe36dc36893f30b2a164c16d83ef08964d640ed8d0d03110b6e1828b330f0a2dc416f837b217613fc8f6841f138e259456142bf97a62dc45d78b19057e034c5af83dd0db2287c80c42bfa1862ebc7da8d0b238108c63cd88b1002208c484a84df0c6e248448b81850cb108c63cd88b116662eec0de8011175e2e5c15f968b02ce08c45e9805517b22e14aa490c3092a07343c287b70fea23f45798aed1516294c5118fc30e5a59bc86a8de7008a554c8cb86fb01a624e45d08fb5132e28f42b642bf972e22c45998bbb037a00445d78b190702187415f807d173e2f645c290c3277209a40388305149e034c5a48d4d17420e4c5e88cf2857f2c6402a92d100aa2f4c5998381177600445d78bd915d62d7c15f864315ca3694231846f1c3a0154388879b11620044709866b0ed10afe30e8b8501a609e62b18ba084e72354579423b838e00a20e6c1cd1ef904ce0998b4883fb199c5d0401184f22f1415f8011122a248c48f82c880233a9c3d68055057e09e45e2864904e60b240fe9067002208ea164cb3316e20dec5e98bbb17b2365c3fa83f3113e2a0a139cea70f5a015432492b1211a2d245e982bf177609e45e28b3317b24aec13942bf9abe1e9c13c89151246247c5ec8b7100aa1c2c13387a10e82015c5c281b128722e8433d82ff27762c641f984f51b3909e6324827905b6327a13cc79500aa1c44324879b11620afc5ec82791bd6365c7be831718d909e65998bbb037a1e545e987850c921e6c45882bf17b21b045a482c9060a0da413c8b5f19b240041a583e919063e8c5c290c316322e5caad9133187a27ac2e680890cf605142118d4d25724d3a16dc92316e21e5402a87110c921e6c45882bf17b20b6c9dd8559163233343d0874109462e140d884e913e633140568c97172d0b6e324879b11620afc5ec892316e20fcc9d1836516661e545e982df00aa1c445a482c9060a2d7caaa91b11c763452164c79500aa1c44324879b11620afc5ec8b49253a248c13c871d27460c7c069943905fe06c4471874284f32dc45e98bd916662eec6cb81bd0fea1e1444d8d93276909ce5ec80552a7a099c38587a71abe34bc3a0892300ae06c418d42538fb21f742c285348023004402a827304a61e9c26082671cd909ce7eb943920ce2d7a129cbbb178a2ccc5b880551b2e245461b8d2916be26ec977423b985e244a0d2c76f034a1da2103c3d118363a44164876a83fb1d7402b41afa9aa0f42008c91f0c921eb44728011254105463278151123e16ac008928482a35a2c3278b710f4e2ebc03e93e906ce0fcc0d7937102a213040d896211a56180c5af81cd81a650e20d7c3f306ce2ebc03e87a70e762f348a6962124b6180c57981b114a626bc37a86ff0e821d0c5e28877094638f4a4e4133860a26b2068c8bf035e015a063d159091a196a02acbd3179a031c5798a8b026601540618b331ca62eec3d38ed501a105be4918ce4826701640638af315162f345e9813319c2248c5998d5f1ca62eea099c16f02662e5c02c86c117b2031c57c894b15e627ec4f78bcd17a61cec5b883f30db22c640e68b331b2e0b7c1bd8c232776)))) (q (q (ReplayFast.packedGroup 6 0x425a16dcb8517b23bdc0528ba1113a2ae472b805b05b50c665ec8bd71ac62b5466e837f06310c6e1648bd916e22f5c2518d6315aa337471b831987e630241c68d4a86233bdc47e8ba115720c3c385805b0e7d097e5e9812104360b245ec8b7117ae2d3456a8cdd06224afc2518b71169a2b7c4a58add1502263c5698d4d15aa344c544878317b22ebc24a86850d161a2471b83f304be2f6c601889d113e25746dc895312fa28b402e8015095a17a4001862b00da2e5c0b68f691d66115c88992e086232f641888bd685932f645eb8baf0c2618845c28be517760b2425183118f062dc471b8bdb17da226c62242c98f062dc471b8bdb113e402c6dc421b82422f645eb8bd3175e1fd4ae68bbb0436184c3108be51709086e5ec87f517761c2c3f08b7117ae2ebc10d8b85092a0b2416d88c115aa33741a081b1275d0c3e3c8806085b72dc43ba8e3707e6367c84b889d19a22b540d88cb91caa1d1a164c49517b22dc4a1c8d9e84372f643fa8bbb0ffa1fec3f08bd7175e130405c93b31a5e1d145e28b330eea01840d88be707120b7c5d08e8b28722b6c56e8c5b157e251c54083f704360efc0ee91a90b263e9434e8e5e857f1c2c02d834084a3134c80d84ac834f1a742bb412182422d7c5b8892f17ae2f4c5d795531c6e01c41ee8251170a0b2456a8a891a2636c419b81b1057e017448690091d5e2eec2f395911baa128c25987e1034e2e640da8bc4859323145f6861312c50afe5e68121175e24bcaa98bd71c6e01c41288b8516be2dc41ee8bd3057e2eec3c192e904de128c1d842bf841a1c74a838ba1057e1e4c88c42bf979a0f745e28be90efa515ca348ad515b616f42dd8d13157e2a6416e956524aa24c2139c9b9038109461068b5f16e20f745eb8bd3212e480456a8adb1632344c55f8a991b620cdc0318273177609445e2877d057e40245e68be928d20b7482a8b88857f2eec0c78c2520122f32128cb5f16e20f7456a8d13066e018c0d88adf1296420c5698c1315b62afc2df87090f2640243a095ab179a1f8412882bf0e0e063c8f586bb21863a845a442bf98260b2415f425195be252c68182d724a6106c41d825112ed0b2649a907322450afe3a4820d137e2ffc0f5859310721aec4388b4905a20e540fc824084e72dc45af8bd7212e2b5468990811b622a243108bd30f06300c0db8c1904e61a0c4ac91d71f9e1caa139ccb90d263c92134c79f178904864978121186e2f32090cbaf125e09a45eb812128ee2eea12ac8ad06063142090cb7117a61be43f1878306fe230c97491db15aa2b6c56e8adf0946344c5508abf129604848e7833700ba179c5388b84824306dc0df86f90fc60eac44f8303060a0c2c19683290242095483584a70a7e20ec49e93e10f8d048637c87e3075605ac22984570242105c16b80e3027a0f64216824b142e2dcc3e0856f006109a61d58bd717a651dc5dd8783186e24244868bcd0fc20a841ed8c350df2595c29d855d1c6e476c46192e9037e06dc56a8d131542099c5c29509113e0c2c12a86771fb22e8212ac6f912c225744ec8939090e4a243e3883b04a9099e34385d322fe306212fc7f52731094e49f895d133224e4243921a846b06f43c48383046a0f2c14191d7158508d64b0895d141e254c95583fc84631b3c2c98d190cb508bea1c8e8b2bcd03e609680f90a66572a084c8b9040204241ae4117822e046c0624217aa4e17920c2ce3916bd059eb1780511fd214da0a8c29d2331040645d838f23e20d74258821d1dd61842068c84d0fb2097ca9240c7a872034cabb40ad973619ec5be40ab8b4612fc2864011966602ac5e980c70f4e01540689009122e2dc416f870b02021d040d8873f097e00448a68ba302ce2d7c0388c0507ba345402b95551c5202b415f40d1818e1e9c05580550e1604043a081b10e7e12d425f8011229a2ccc5ec84951592034458c83811a562d7c069825281a301548a687a70e161cfc25a84bf01a2094a080c011018e02ac02a914d170a2ebc3f082671022016c0c28bd9185e50e458c92ed15e6294c13440ab80fa2f640638011175e2ccc0558b7103ae43ccb4594970c26190c5a495cf16322e5c5c28495060a01a461c90bb1f6a0fa46f640ab80fa2f64063801107e6453424a81cd1b3a2bcc36c8b192776308c1828151218630bc0558056818f00445998bbb018e2f143bd81010c86085c5b8822f00fa1eb45ec8231116a0e7c00c823504e6554a11acbd917761cec625823484e71eb445a839f16e201f45ec83f30c860dec3bd81bd04e6128c887930115222bcc6678335113e24045e08e8a84e70c5c2f2850d223e167c2ff80fb29a508c61f98bbb178a1bdc599877b037a2d249da961b13e2128c4a38a99237218ea117c1010c862eec0638bc5166606f41178a91076a443a117cb331776031c5e28101042e2dc402a82c917a60dec0de89cf199e062457081df16be2d2445a8643045e0f6c61a833d097a402a117c3171ef6443489a9624842f040432181d700aa085c9688bd8842f040432181d700aa2f4c0638bc516662eec0de8011175e1fd467d81db18862e8457a8d7b16be2f0422f41d78f5a24849f44101818e015c6178011175e342c5d08b8517762f1437b8b330ef606f40808bd900fa2f4c02a816703ae227c7eb95530bde32fc4aa8b71042e0cfc45a83990dc6) (q (ReplayFast.packedGroup 6 0x339a018c78311822b6c55f886d05b60ab400d8add1502111c36b86cf02be4d2401840c197a62f5c3c188c115aa2a243958add15022b6c55f8121088e2ebc060801f0a96151483d903b0dae0b6c9a48139055a00c601889e723ba0b82060cbd717a61e0c4608ad515121cac2518c1115ba263c5698d4d15b62afc65c8adf017223d40908447175e06f40db81bf16660a044ac895d184e163c2c98a3112a600540608b85095229c460c90550bae0c2c33886c30d96290c0a68b9709a2039c5e2879f09be141c00b8b19028f0e1406240e7937a2a6480b8e270eae25944ef81e901ce54640458146829b17cc2fb808d09a6405c850410b8c72141428684df00c103064ae8a2d094616fc25685e700ba0c643c188c115ba263c5698d4d15b60e1406080c500fe058c3638fa522c2405c5cb8c79178902e60908bd717a62ebc5ec80510fea02e456a8cdd02162e1424a80a51136204a085c5bf17a6048402880b915ba2a044c78ad31a9a304c56d8a99157e2b546898cdd15122f643fa8bd70f062ebc118810b147e059c599907723ba0e0c44d86fb076e487478a410b97b22f4c3fa8cdd046216fc54c8abf15122f5c3c18185037a06fc599814d0216086c5cb423187f61a2c482421b8f061fd42df8185037e08346bd8b5f1dee2e8455f844704361cac118890506660cbc134854520f640ec16d86a119ce0ab4a7d4269836208342df8abf088e25741408953145a005425691610d2e1a84363949b1f4a03141799017163209a49e642318d1225741408a2d0d8654c210dc1b7037e1fd46bd8b5f1136228445186f70df6250c47f8bc50d120cbc9548b4924124e920c2cd610e66315c94b86fb0d161a241fc8f1482172f645e987f519ba35ec5af8ef71742344c5448bd70f06059c0858b19070a460c94a814d030a35843998c7d0dea128c5e28c4f192506161068bd90fea35ec5af8ef717421e0c22381b1030a226c44f872b0946324c6448719189e2f120c2c385252a1fd43c1894311fe1a24199895d0502254c3659344829b2a245ec8bd30fea2f5c3c1871d0309042e5ec8bd30fea33746bd8b5f1dee2e845448bd70f061c7400b839b24d22d24ade8305252a042c03f938903a605340c2d36b179a56a43f586f912e5059e1068bd90fea33746bd8b5f1dee2e845448bd70f06111c3138b19002e0e6c9348b492b7a0c14085807f2712074c0a6936b179a23f479a87eb0d121b24140414d829a2f14388941d1cc21e7c8fb414d97ae1e0c38e874919f61bdc03081b119121d92085c0170c561fd466e8d7b16be3bdc5d08a8917ae1e0c63c80dd178a018467d8e9b0dee2e6458381b112e6549c6448ab881732f5c3c18baf11822fb470b86130c4e28fc5c28b192b4a0e0c81e80a11ace2ccc26d80171bfa47c40a6405197b22f5c5e98bbb00a21f84ae6870b021602e49d98bc51666059c681838317e1059e38587e11a5e0c3c05c8bc5098240aca1c8e8b17422f645eb8baf172e3ed44dd8a3f1d762f9c5358a7f0ffa1f943fd80470e0208c2085cbbb17b20144ae68bd30242111c5eb8baf170a12541a58a6b14fe2af4579816706d22b5456d8a9917ae2f645dd87e1092a32e41cc8697175e2e14310870b0ffa1f943fd8185071a38e41888b1912b2257410d8993147228b436b836f10c60c3c08583930e7e52742ee9579096a01740c695b50a02572a1ccc70b0eea1df439f8bc5094612d4a4e8185116e16321b4ce17212e383c3c48bc51666061495495bc86972ebc681834a82cf2ebc5e98bd700a22e1424a836902422f64ae686210ffa1fec367886911822b4c609816687272eec2519659199a122c242834d8ea62f120b3cbaf170a18843688cdd19722eec3858447071a0c441a681851f963f34a4e81370556059a1b4c62114fa2b541b486ce869b2eec1c68b19069a25745168621088e12bc1a585b115a62b742eb8c131a9a2a0402e8ef10da23f2c5cb815d1f9a18e4829813705562d221c6c62121f601a41c28ad51c0632e41888e6286f710c4b1d852b2b390dbe5c28bd9174250e461792450d36486c2ea84870a390da64348e16869b18841888ad506950c4665c8cdd26b62274b37421b927e04e487741679cea2d22028cbbb02422f4c5d7821b00a2059c5c28bd917ae0d2c56a8cdd06210d2e70b90971c1e1dd43c48bc5166656f418dc0f50b49059e5dd821b02ce40ac51f4167975e2f5c5ec816717423bdc5798d031776086c46283850633177c3228b1882cf2eec028821b17b22f5c5d7816700b64dac47e85df15e61914681825fa1f62c620b3c21b17a62f5c1878d2f04be0d2a028cbbb04362f5c5e98e8b092a179c18783190696016c18d82c9105e22b4386870f05420a540b3805107ad0d2e2ef86130bce1cfc05c86f50e1a1c3c3858bc500a24dac5e68be71f0a19b218dc4951776086c7f78e8a863312545dd821b1d16177c322830f17a6097c697805b0592155c89685e685b72304656887485931cfc78f882e8437086c260849484bf1c243858be88437128c5ec812117ae2f4c5d7821b15e63bdc47e8ba1113a3df455c84c1170a18842ea8cb915aa12fc46295af2b79086e25184c11a06294c5d78b85293a385c84b8e0f0f122f14599870907ce56f2090cbd717a62ebc5b8812104360b2412f8bbb06360c642608b85092a0b6c5798d031c6e) (ReplayFast.packedGroup 6 0x1c7402180e7127e4bac4cc897f07620e1452187bb07720ef409e803f051a03c2073c05917ae344c18383e919ba23ac4808a030a22039c76f8685082e064c74183831b622ccc13f8b19082e26a41b78b7084ff0e0c599836d0701039e689830707d20cec4758a0319ba35ec13f83bd007e038c288813d082e1fcc0218199120204743f0819300ba3a0c47a83ab07620e0c6d8836d070a290c599806d0dea25e44c980f10ca232ac0738381967a2cdc67b93ea81cf039c5828b6116ea0dbe17c89251aa1039e3d283ab0e821cfc0e284bb2162572c8d380a316162c44581946d124a1f6a021c1991a260c1c1f4833b19ba23ac480811d1af61f840c98e8300b2280c2e4804306de1fcc13f8511077a04f432a80f1132e25f4036838507022f245c08b9d165e1c2c0738d2e86df010c2e4811d0a9e017449f897f00da0e1487f8b808333344c18383e9067633744758901023a3a0c02c81990b92010c1b7839f00d90dbe66e88eb07d224046bd854f12fe24fc8ca8bba8333344c18383e9067633744758901023a35ec2a78e8300b2290c0cc838500be2edc8eb957283330c1c66e8d7b1f221edc68983e9067606645dd428da48e01b20ccccdd11d60fa4480811d1af6153c5018307232a464c49f8961133225fc4ec828d04ae19ec0cc419397a605be02c8a031a26337447583e9060e35ec4808f210bf6153c0b785bf06de1a040c98e83067624fc4b0897f13b20a341cfc38517ad064e1b78a0319ba0fa479088eb0bf624046bd854f0d0225844ec839f0caa26e40b787f51a260c1c5218193041a01140b18bbb066e0e6602e831a86df05bc2df8cdd11d60fa44808d7b0a9e17ec68983b106de08341c18045216e1b0487e436f87620dbc66e8d7b0fea23ac1f489010bf63c845018398876f1c2c1a043b180b22f5a0b7c05917ae05bc1d88b8487330e640899137073e064491c89d4873333746bd87f511d60fa4480854f0bf63c845018307127e258405689991372276452181c1073e012c1cc43b186de33746bd87f511d60fa4480854f0bf63c845018d13060e4d6c3668961132627444dc839f03320cdc1c181c100020e660c8954483333374475935b07d224046bd8a03060e17240318a4301e204f40cc436f99ba23ac1f488f510c224046bd854f0fc217ec7908a031a260c1c1d58e8306760d941c18385023a2ccc49f896112ba26644bf89d9051a17240318a430332105ca9a8ba12b7a03248588ec524ea2f120ccd1251a7a0dbc0cc416f99ba0fa40b7438d99ba23ac1f489010d0235ec2a78a03060e0e341cc43a3a20e44921cfc8eb07d20c1c1dd91370562441a1ccc0ad1485075e66e88eb07d235ec480868103ae4f7a1c9d1051485075e2a78a0311d60fa418381d7071a290a0ebc8eb0e0e1fcc50190390f76075a1c6c65520a2064489b41d781ca0ef2056c2892986064a02cc1d7015a016466e83e911ea2eec0088d7b045e1fd45e987af1ab5075e0568cdd07d22e840b7d2471709043e3d781a311c902b602c8d1319ba0fa4008810f0f3a02b44648b8502de59245dd416f8022013c5a48d4f202102b6008810f0f3a22c468983e9060e02b41b4410f80b22eec6898cdd15120fa41838bc500ae1bdc05685e30bbe017470a833706d222d46bd8b490fea0d9c5e981d716e102b602c8bbb19ba59243238b190c7e2ebc2df8d71021e004202ccd1311ea02b41c98011223a18b45cb816f00ae18fc3238baf16320e3402c810fa9222d24087885b16e10e3602b8647163200443d483e901fa1c2c1a0873f071a06c45a4836b1d0505be056911d1a260fa447a83071162190c0088b85092a19340b790da872702b41f48cdd197223d45d0822f0c7e18cc3268b850cf62aa21c6c4bb2bd902b60568f73002102b66898cdd11d60fa447a8307071a0e4c9f488e106ca35ec4808c83066e1f840d8805d0e821c2438585e300ae02b45ba87e5123e2f4a1c9c7a900210e366898cdd11d60fa447a8307115200445a487a927d235ec48087e10e8206c419d93b500ba2dc42f1892309290dbe01580f086d323842f183651e190d2e3888ba883271c8c0c9431b898218f42f243198912428a140cba117b250e43408c5a84d3188470b8ad51972435472b966f22f10946061892c846312cc9bd85e484370e54948419b8f122f4a0c2c3e318b505a63c08b3282cf1e4c18d416380222ccc1c18bd682bf1e34030414d865630820a3c105188d042e42590dd007210cc7a188d881cf1e6403040c18b261a6c367408390d6020cad140319176323200ec94114f21aaa00dcbd717a61e0c4608ad5151204845d78c110e56030400d858f0b2600c42518bd70f06230456e898f15aa32e45d781bd036e2ccc00e85bf0952595453885d721aa24d45cb8c2f12a200540738b19002e042a073c169028d0076251878311822b745408baf170a039c8158651003a1e0c4608add15022b4c6a68adb175e2e5c7da950122c24f5412884ad02be405c81740e79742177c82b902b0c8a1a5c5cb8b1902d24f52018cbd3021a00742518bd70f0623045698d4d0d861a1c5c285e70bbe40ac322937b172e4eb40db91610076001a00dc01b17ae2f4c3c188c115aa2a2439584a318222b745408adb157e111c16d886d055a00c408c86770d0e1b545d08b850d2e177c0cd81bd0c5e0b845cb89e10d42))) (q (q (ReplayFast.packedGroup 6 0x29447f868f0d1a0f6c6048d7b07f22dc45af8959168603fcada899d18ee063458c8bd320aa1df42f0407d91ea2ae4029943880ef1eac4548743096a128c3a087e117ca2e1438e820d00222f5c0258bcd0dfe015c45d95bd16920c1403b8af31a0626bc5f8949f185e2f4c58c8e8d2ce901de5c288f5115602949ad8d7b11fe19ec3468b5f07b60a1c5d08b4312c256d44dc818d0381015e5c2801117ae2e5c861805715e623fc194832f2405015e68189af064a484a02ac01117ae2e5c30b8ba10cf6372c47e404b8fc22e140088bd7101202c45e98ba1185e1df433d85e106a638b458c8b972b7a26ac3028bf280230044025864919c21ecc0618b7117b20fcc03b8b8500ae01f405b80c7174201549238aed01a622a445a88b105fe04cc5e281b10dee2eec07e874081a7012c3248077002233845b880c317b20fcc5c280571742491c57986d929be2c6203bc011009633845b880c317b20fcc324807729222f4c5a4914d060a0d9c5dd87f501a6041c00880c317b201dc5e98055229a2eec3fa949116920c140258ce116e20fcc3d986491efa50e4a8d95e109360da4251803913e249246218202820f00440618bd900ee2f4c8a68bbb0fea012c6708b7129222d241b3864911622f142f1951b00ba128c5b1843c81a7413491240b7809600446178127218501f60258011123e043a03bc04b0c7e004448f87af27d1019698a880280970044025806500ee22c43ce922d11b60e74128407780fa0e1c00880c300ca2f4c5ec87f5178a1ddc37b807700fa012c00885df0bc6128c3958a87151e310c609898f15ea12cc25e80d3177e3c2405b802905e624b2069c01100fa52445a4804b0f66178c02e8b97175e2c643b88b71073a23844558b271af6105c6538b5e816f1ecc1d08bbf002e549c4b6802880ef01f403280110f6601da03ec011016e209c0698bc5002202dc5d7804b00ae342c5d08b8500ca01545e98b972a9201f400b80c317b2031c0838bbb0dee1ddc9b481db1b322bcc538938e820f1c2c07e91470e7e297425f928b1e1e3bf2069c011016e0e84025922c816f2ebc008804b00ae342c5c28b190c4602dc7da80d3072e11a2069cb85163202dc008804b00ae3ed45d786231a1601945e980c317b2034c5dd8f7308d1015e02b879d119102de03e88b3009600440d188e080fb1ecc008406580962ebc008807d25361ebc0328b8511921254617875b00ca012c00887af00fa125406381a325362dc45ec8d9d10fa2bdc5408af314a6012c00887af00ca23245d08b8500fa2f645d78b97293a4fcc251858f26f90196008804b253601f43d78107009602dc7c78011163252445a4830500fa2f64025929b16e20fcc1be8baf02da02dc5e6936b10c208345d08e8b02de044c1178f110c06019457b8af9083e10844a584571b7a17941718aa5094627844f18965184e16443f88550816f0044025929b16e201f45ec87af10c22ebc10680b7174250e474581911632044c0b6805f06fa52441f98d9d1e222d245768af92aaa107c56c830512962e5c30184571166335c6de82e3063e27844f281b723ae4144099419180fa0044025929b0f5e041e0838a9b0742498445a888282df0174089c07d1d1650e4008804b25362dc45ec949118922d2205bc01100964a6c5b88baf0bc601740898b5f2c5a14ac299816f163205b40089491016e2d220b7d29b00fa2efca93840f1e7e00a417a82628227012c2f18011253601f40898b1907422efc9308f3f115222ac06482e91d82549c01c826d020a508c1ec411397822d2402585e300ba004494d8b7100fa2f645d78371022622cc5cb87711316344c9b1411396920044025929b16e20dc4059805d00fa2f645d78e8f223e55b41f9866d087a14cc6899601143a4cec5c740e780562d7a069cb97170a015c13c404b8022030c0258bd880b319b45a185331861012e3098baf11ea190c31b864f170a073424a90c3172e2c64b28875b15522d7c5278a5301a635345118af317423ed432f822f2cfa038c1ed8f78808711d4415402b87d20c1c689805917ae00ac5998163008a2b9c19b8bbb00ba010c840831b1709010e02c8bd7005601143608d1307d20c1c0b1833700862ccc0d9906315ce05bc66e88eb1af624042a7893f25d629bc0eb869100c6064a015c05917ae0834089802b01ce38dc0cc402b822608340218a0319ba23ac1f4830707562ebc6558d7b12020a242a7893f015a2664521804b005600040c88f1c81cf05bc5e982f900b22f5c4928257070a56f458c836f043a1ec4073425782de2f4c02c8bd7008606c46898a8907d20c1c19b805d05f23be43d892f70fc24f3458c8069170a0c6c31e8bbb0bd251ac2518c6f28b62f1209ec63d25e5044e0b78bd300b22f5c5018d1319ba23ac1f4830712022a1408990b7175e0eec1c28e372b7a105c1b78b188097337447583e91202010c50191251a7a064432a802b808633746bd828911d60fa4480854f12c227644ae89b7127e266450183070382372412b804b01e200ac09e83a2833323ac183804319ba0fa44808d7b0a9e02b452182890d82344c19b85c921fa010c66e8d7b051223ac1f489010a9e0e347bb41938d1a17241c9895c81b7192c06d40e7830616847ae88971ebe4a3a021cd13060e0fa419d8e8302de280c66e88eb1af624042a7811d0332) (ReplayFast.packedGroup 6 0x9b402c8c7500ca00e4a3695e101710196219957e80b31f2c29895f31f51015647a8f7d157250e402c8055019230c4032405591ea3df455c80c700b250e407e80551136042c0088bd700b62eec79f8bd30f06035470e84312379035613687190fc251ec61680d52bc24c7cab8937f16ad042e0088bd711ea50e455c805b17763df406380591e7e2f4c3c180fd00aa226c085947b07fe14ac06a855d14c25784ab883c307920f1cada803911823dec38b8ad115b646440d684c7153220d41a6410b91ea00445eb94391572016c5dd8f7d018e016479f8bd30f061f8402a8b85113e226c0858113062e5694ade8ad523b62a2465c8d130e56128c5388f47066e2e5c47d91b48227043ca4d875f04d610c41e8410f8a6655747c5941b0ccd042e61895b507ae0a54530405980b250e207ec6b108662362063c055170a23d4a1c8ab91efa227444d801117ae2ebc05c84950c42218408780c702162eec5a98e1715aa32e42eb80fd062e044c5a440fda8720196032852b01fa51ec014837b028e3d8c60f410b909643740648065007230c429584332b39031e44d889d157223d4a1c8055170a2ebc00880b9092a043c7be8bd70802049c5a98bbb018e042a093c89b113a2ae447a943900aa2e145d78011017212540878bd70c42395c25181270e16057c39f412780aa23d424a8b8500222f5c5d78621113a385c56a8cb90bae2ae47be9439004a56bc5a480b910c22eec089ce1715aa2a24310889b23661cb447c8eb4821f00445eb86210fc2016c5dd8b531ac21f0c14381b704d1016607f840100b101567be8ab911ea50e406987e1113600445eb80551666030c8ee8bba81a7034c03280fd8e2e1c64ada88ad0faa14aca3d83d681a7031c1bd80650a5614c4a3d81470071031e618831d0a66200a061c70b00b60c3c697405591ea50e455c805517761eac385805b1a5d015647a943915723df444d801117ae01545d780b90f622d4c17c855f013251ecad78bc5018610cc218946d1d9200e458c859f0a624e4c449889718ea2b543f084632aea2a24771872c8187157ca318c3109663d1c2998ad109aa52a202ac8f528722ae47be801117ae126c06995e1007210c402a807701862f14388879f09f5030e3bc88c315aa2a24a2d80b189464e1a03bc01117ae0d9452d95bc80ab22ac180959c8097012c5dd80d300aa1bdc0088bd70ef202c45c28301270e128c3958c4315b62bd446195a511fe0e141ed80771632030c01440b180962eec069801117ae031c5798a8b1a06516c6ee85c30161031e0258bbb01a600445eb877911fa031c5e980fd0b8e170496c40fd8162391c56a40c781a600445eb88ff0dee1de42d48925140a2c643128ddd1ac22b5454485c706524b4a02ac04b177600445eb877911ea2e84a1c8055170a30bc33d80c701622b5466e80a501a71f843fa8ef917a502c637b801117ae1de4a2a80b0818f00445eb8b7101a62bcc68194552842031a069cb710cf6367203ec07d0d0219fc4b0407d920223f41fb87ff12c1015631e85bf009600445eb8bbb0ef21bdc02a88f528721b04069807d11762e5c08388c301fa2b545448d16820f0c0431e801117ae0d941c28e371632060ca1380171e9e0d5c03a823f05e600a207ec1bf036e23d4a1c8ba10dee00445eb877911862b5456d8add19ba33c45218a9906520c2c480828111fe19fc3fa8729184e25645588933099a40cc4cd8f2d1e95034e47a943917421bdc0088bd70ef222944dd88bb169256f4ad28ad515123374689904128be39440db90511cde257202acbbb00222f5c0d88055170a18f406988a5137622ecade94d12b49034e02a8b8506023c0c0d888f528722eec0088bd7115601f49c384a30e5e2a1c62189ad15b601c44618e3728f63552061c3950306509c1aa92d4816f341c014405591ea50e45d08bbb0b5e0154058cb97117601f600895a502662b4a02acba10cf606c40088bd70c2e5154a88866115a9014e6ff8b18809700445eb804b0c2618f43258d8f170a2c640298ba10cf63812029c0110096192c58c863d170a2f5c02980b115e6340ca4f40538e3a08340d881c500a9012e3d5871d041a00445eb88f517ca2e1402581b1038a072402980551632005c055802902fe01dc03e80c32ae21ab486180b6818722a433486670dd6445c29985a9096a0b2205bc01117ae23145108cd115aa2b4c02e8d131e9e467c1ca813280fb005c0088bd706ca38dcade8f4f01be3c148dd812d013a19b46e28c3280ef22ac1ed83e916be03fc5a1405580222f5c4558385293e18940348ad51e76288465c8d1303320f6c7068dc116be2d0c45283092b6a380c2ec84830d1a3f6a029cbe5170a00445eb8ba1185e19ec0298b19070a381a029c8f52872012c0e481c503621eac5f288a9002e02ac014817f00a61cfc25a91bb1e9e0e6c1ca82fe80a72f945c28ba10cf623d4a1c801117ae1f8439e88fd0a1a2bcc2d48d0317a61df4a2a80c32b49012e3d58be5170a22a43a087430fc2128c03e8053174230bc02a867b117623f4576804b2c8e04ca029c8a90f561d0403e80770e8615745f2805301622bcc4f78d0317ca2e1447a801117ae527c58c80b716e238dc9da9213018f2d24061c8bb172d02de3d5967b03064bcc41740b191521eac3a0807d0e8612d425187e1170a00445eb88f51156)) (q (ReplayFast.packedGroup 6 0x17464d442d8a2a19e432d440f85f255821f6c477110e11ea1f3c7792682490478d43e3807a0d121e7c179013a037a005c00b0a010f360de895a8797147490d43c98c2a45647e993f2807f00fc08880ee878f350c07743c3949e27ac807421183e208421e0d1d70e5d0efe38684990e7d0ede317835125624b44aa0862f076e2d7a1dec4e11db90ede1db83b1221a45d466443b7a56201121d8c07507250e8e73088b709be1ae417543a1871e03d40fc94c8873f2eec5e692e917a50e7600b9322872f228c184830b000e1cba0e6c4c1039a54721bdc38306f50e4e1cd8ebc871b0e548d3835e870f2e5c30d8bae870313742cf850a86f71e1c0de8cc686e30fcc19e919f00ba387c39740b7802e0e541b8803903ea0a5c05b42c3813a0b0a1b8c017072a0dc401493c909660a5c0f891a71c010a5e1228297048d0dc625e859b0a190dbe1ca8f4e86db3c4c78b43538e1e1c241a940d982f2502406c4369a75a179a1b3ccc90de10d6e8668e6118f21e5c42791f686af2084488435582b24fe21a9c70d234e2d021a8cbbf102d0d3625d8c308697008c9e2829718ed0d0628080d8867722e43b5431f9aba31bc9fd80388637055c6c8430f917214f217fc037071e087469f42ed961a187c5c542c9823e43f2152d59716e103e60828033236e0f4c3c580f908290a565eb8bbb2a3e2f12146c00d006609c489585e723b2149c61a812d28f61052108c26d04210a063f987f112b109fe0b2809484f33e4447e42698c964c3200dcbc517761bdc00d414f8f3e1c440a74263916e27dc92c425f8e261c54a0642578c720d4426f8a692a561c542804251a9d22e42117c8bf118e3dd459692931769086e2d18a04842f16bc33886211c05080e0c18e8883b7137c3cf838f07ce30346f18f5683af0e3c9f241cf8f3e137c31c809a8063359c01884d721610736387870d042d068e3c8870909be347c281857f09d9066613682651e4603dc2948028832700cc01a81af1d2106462388247049207cca27416f8d1a3efa00ace7f0029057e26f8faa828f1df441b91ae8267190457e412785f20e6c9e54113801e00a2087c35b04360d8a085c2952701041e0c1838f0c961eaca1380171e9e59ec04e80ab005204b46e280390b3a15f4640403181424084018903d0b0e0872080c7a51a5903f69d390b080ef0c5ca384059870645da02bc8090695015605494c4809700445eb805700b2032402588a90e161c4438c8bbb178a015458c807701ce2b546ee93930c26187c5d785e3172e56ec688407780222f5c02b8b5f00961c2c5dd80d1170a015458c8625118200ac56a405580222f5c025870b1776034438c88ad0dea03f402c80c900ae2d7c02a8077170a041c28081011692509c9064107970a00445eb8b972186185c03892d280ef549c6ea404b81fa0164064805716be01540088bd700562b5403b81071776034446088c32b4a0d941c290b116320ba410e8e1926a24e5c51f804b1789041e0e2834080ef015c5af802b15aa01640088bd700ee041c58c83850216230a083c05905d2015c5af802b15aa03f4064801117ae041c5cb810f17760344ad290b1043a4082087c05900ee0d02083c07700ae2d7c0158ad501fa0164064801117ae041c085c0d1076e2eea083c5eb00222f5c46095a5147e469ca1340d196a61e0c5e9407780b20ba402b8b5f00562b541f4807101fa032447a801117ae5934295807717a602e408380392afa0bb40688029222e042c08786690d5a2e5c0898b19073611fc36d8f4e82270e1467640d180222f5c0e4829d17762fb4ade838524be2c6203bc05900ae593429582e916be00ac56a80fd00222f5c17c80770046072414e80d1177600e45a994231b764d7446140778022015c5af802b15aa0fa4038805901922f5c0e78029222e043c0898b19024e01dc46295bd2162469cae541278022030a089c01117ae527c6d490071709043e0088bd72c4646ec2b9410b80222f5c0c0817d04be2eba07ec05716be00445eb8b3301fa2f4c3c480d4820f040c85740fd9666016402b8b5f00222f5c07e871110921f6456480d50eea1d047cf40fd9666015c5af801117ae2f143c080d580560e0c8a040d38e224792063d24d0da101de5c2801117ae55c43108625175e2aac58c4065975e18845c2405980b62eec3f0805716be01540088bd700b23cfc5a9807107d200ac6bd89f515aa2bcc5768b33118623045458099070a184c5e28b190dee516c4d684a30b8635945c2405980222f5c02d8bbb17a61e0c47a80b900ae2d7c1f4802b13ea2b5459988c3118256941b283850c262c640c19267284e005caf0809d2b421b4c530405780aa111c0088bd711ea034c3f0805b1776015c456831718622d24ade853300b2199c33680ff079e3cfc3ef8bd3017220d43c18bed0ebe46bc56a8adb054a06b42a38a891a262afc5e28e9b1c36394478b886e80b300445eb8bfd1c5a2d4c5e9405781a6015c38b87190f9a56da02bc0d300b62eec3f0805500222f5c47a805904d610c41e883d91a660f6c614884d10aa23fc5e980b9178a2f7c57995e50dee2a2c68191dd1822230cad28b330362015c083807680b3034c47a801100b20194ace956d101a1d7c05c406580b210cc01c853100ca1f7c1e083cd1685019629880d3283619bca4d810f2b690166069801111ea) (ReplayFast.packedGroup 6 0x22ec73a94a3093e048472690992a4e10e411e45458a721e0c38e886116322f64182862f0a7244e42ef805d00ea128c1378a1b073d0aa61868ac51bbd083e10782a88637582418d952a833f067c9ab453f96c219c45b2453d99ba3bda29dc3171361081613582048a7300445eb4349918a0e1c31380ed839e2c62072c8c515be252c56e8a8115aa280c43081bf036e06f4599853b0a7255545af809916e22d241ee95c9179a420c076903916020d24072453b95a614ec89889ac8a772b7c4a58ad51a2616bc82885bb0b7a279449d897f16be2dc41ee9391066e05b40b5806c8a731c74027452983623fca293c37f23dd149641d8a3a84731b3c11c941912b1148e6088dbd22f1146e36785f30aca397a289c8090e165472288c71927350a3610c830b05190f8e45c83171cea26c438a87130e72569ca5e8362808301041f144ff8c56442a27dc8a10e4a355a27cc165028a114a27ac4db0071113e0638013089e088a258d03b0959129e48783db2a1112867d28fcd0da911863aa87590e02134222fce0f15b62a6410f89268833314c6ed94b722250fb634487f11c590f0e39692411fbd0eee2518d56828b05040a2911486d3174c946851e81e310641ee830515aa2b4c6898a03182641d46eb8ea5066e49541dd8063027603c452189970b6224e21a7c9b5038102d65698c13092e0c1456f894b15aa344c1ed8c3508a60cdc234853b016a045422f4321a74e129a161c26b0e1634ca146c5b9148504261c883170211040617c810083334a4c3c381bd1bc9044e1358265033200e4292942b022509d677083a4816f19141d880b704e305dc16142378e5a0cbc47f4227a13226aa109c42117fd06868198f710eaa1d4c0c78219126a48bc92b419d8c2e1a341bf8cbb118a15344e98ad482532b4c6a68adb157e434c9a48eb1235d04960488345028a4402001c0510f222e14001812921860492094c7910e1222dc71e84df0ede0b2c258834f0c2104965a48b19172e0224034801117ae189418293eb0e920f0c6098d4d164e0d1c219967d257217e40a28969138228d42698005090a07ac6c382131aad000e0288b85163201a40088bd70c4a2d2418293eb0f221d245d08c2f024a04a41e18d4d033a2e5c044967d010e10cc95c85f91f6a15ec5ff8a3509a6000c0028a6d27fa2dc465c8ad51bf506763c88051170a00445eb8625060a01a40928709116e38f426f876f03a60b2c1a3807f1c0e19c45d79099246d04a60288b85185e00445eb8b190c4a4fac0348b8500222f5c5ec941f1c05049660983c281870e6c8dd80d680e73a545a28b3915fe2cdcae18b3480a31e443848d2f018613b4028890b00e61e443848d2f00a2202426084a10f960672028c0c309da13043c8870917ca190c61d90a70e3a049487f81292c460142094c1290e122f9432284c10186429c09290ff223e13b4250937b033a068475b858508c20f52094c129082e030c26084ed0f221c2469790a7024a43fc1138be50c8a447c61d902d0fc222bc45c930b033a588c61580970cda29945598bd8833b030c3c884c11aee13640ce82290ed904a606184ed21fe04a4113c0f50641014604b8050825356ac3c8870917ca191426080c31a5e429c87f911f09da190c61d902d1aee06c43f088af117204a461580970cda09c2094c0c30f221c2469784c1024a43fc2768be50c8630ec6bb89890342588c094890d033a24bc11b823308ed049606184ed09821e443848be50c8a190c61d902d1aee06c48538d2f0fc2206c41581a106d222ac45c936b09f2089c09283d304e309c45ec4125824a43fa138c27517ae4fac27a422789f21e443848d2f10360da461d8be5117222ac061882b034213042768645205a35dc85387e120ae43fc7bf9623025209c426c871b051a2d7c5ec84fb170e0fb417c847d044e21dc3b644fb94ca35ea27cc7910e1234bc1b488b9115620ac7e380c309da13045f28645214e35dc87f962309b2128427c8ee90a72056482b44f9a6be50ac27c43698f221c2469780c3105613b41b484d900e50da60618791098235dc3848d2f277e4d8443c8f52834304b487f40c38f222f943228c3b098235dc0618fc706d2067c0d0955309f3179c88f815107ad13de34b90571f690da63c8870909824092061c7910e122f9469780c319d213042f388250c8a00640ce8c3b1aee588c0d08ac902a2447c27b419d987613043c887091a5e0a8c25085792d01030e3c8870917ca191400c84c1214e35dc697819d204a2b2400681a1018626241b440c38f221c245f286431876130469780c309f21db426e894489f3214c45796810ec6141a27bc04507ae2d7a27ac4f51f5e34ac5ad44f5870e23147aa8ad507b633741e88ab289db1c3c3b341c5838a1e4c9ff44a78bbe178c25e96348937005c121916703e600e4a9380d88933434c41d8bfe869b2b545148cdd11da19d477b93d7008d09561a68254839b19140e6448b8b5e2b1a243c1e7083e0d0a234cadf12962b4c60984210f92114a232c8651ede04de228813708ad1136318844c88c71c2402b884908c90fde1fb8ba688bf309c9c6444d9176137c3cb8de30aaa5742225c373060a2b54689833715be252c5698c1324860aac7b4895d007a4512219c305230d0b6e00f834920f61fdc2ca867305b61b3c36b82ad0d3a05b476644318bce))))) (q (q (q (ReplayFast.packedGroup 6 0x2c72357cc3100721b845a586ae81cb1a5c31b86230d9e31bc2c780e4801b003453b8637063d030e0be80c284f722e40fc827a89d71e4c384885103ee0bbc3b6889309d61cfa35cc7a511323b6c44882cd058e0f541e880ff115a362c28145698c7e243c386856918691ade3d286b30cae18fc1dfc3bf03f91ace3878e9c89771c3425d873e8d631c24b0346af8c7e0f62356c7e90fce2562355c50f03f9067e019819f03251a4e034837d20ea38349538f9912b11a4603f927e8c4718dc31180388d1707f4b0e822c8d031c5438995268cdf1914683466d8e2a580a335c78b1efe195a334c8ed26d9199e37f92532a25198633d85af19ba28a49aa453d8e7e1d143d58ac8869b16d456a834d0fe214f224dc5af203e491a1fac30707e9095e3cb8256838721bc2a4887281b34c1426e80170b521b9417a849b053e070c449952701b231ba32cc1f7057919560bf86ea89271904249465195da35ea327c5ad1dc902be45080ae87931a641e4464d860a249a03ec8e900f9118e3c684628c93228c720428f885e0a3a21ec5ab0879095e8568256885b23b421646478d6639c2321c6510d7d002632880088a6b194429a410382062e8231fd5b5174118ee88b8ba08a5b14b45d040ff81fe2e82082c105174118de35c8ba08c671ac45d0462f8d5e2e82316c6ad174114c62988ba08c471adc5d045338a662e82295c52b1741187647a804b1e69186e47a804b1201186647a804b17f9185647a804b1b39003638988b7001a13943b440af914602ba1e4c671079115b633d856c8c0f0c1c4b3404791d2011a302c8e719e111be8f6918e88c72024231419188de0642301cafb103d0a3e1c8828e8adf03e42b743ed91ce0fb21d1c3a3204d095e0e782568bef0e3c369437f86fe300a033c62500cd029602580a48927246424945f5ab0614e20c2c8eb0309140e3d28f4c885b16bc216431f91720c7a1c6d0b107190a468588ace83270a440c9426984d2140a1d9c7b1076517ce3888c688bdf1eac4ce406f8f3e01ba2f4c37f1b7117968a78538886b4264ad9431d886a500a108c31d0421042610e8108877b1c5c1de43b18c8a0ec21c0c79707010e863cf83a084c71c4413141af862e06ba2e8c7911909172e45c93fa8b8f213ca0a43598f5659ea151c79105450bb63d89162835b1c440d6426d872a0d62089c26d02250906176824081a3034429c45c18e2a313a240cb3f088510562408414857f47a415f45bbab7a14e22d5ce370a711696a3382be8b373e7c29c4593896a45f21e7c0170c960f3c0fc80170b250d66050835888db005c3cf846c8b271e7c236885d1db10d6645d81f929420d6445690b109ca533ca0d86108b2319bc5d0446d83f203d4584829724da3b12162c0a11356397484c81f508da0d7c16282cd115a42c424e87de8b1b22b47ad4585857e0dfc5b7457f8b124c7c42f82cd06c50d7e45d80a1072a0d7a072c893111e0bc4174401180220392039c01100e515ee008956e8af30044876429580220a52090c011024102e600880b88037004400d45778022434204cc0110131116e008845a86f300441bc4573802232422b7c0111ced158e00895a48abf0044ad44559802250ca2abc011245515460088a3e8a8b0044a9c45218022550224fc01115e1125e008892888cf00445b64459802224ba1d3c011074d110e0088b44882b00445e742e9802224aa15fc01117a90a660088b148487004445e424180222eda11ec0110f6903e60088be08197128ca2d40c9899a40cc7968844815f1bec37e93a480c31ec48aa404b80964daa02dc89f06e6305ca10404ba87255dc02d810500c230c4ada826d0e32012c3ef8d330a2230a42988a7529aa110a025c0112aee016c082946d17b2018461895b5009602e438c80ff015e578401c8f9d059a0a7c20a8e1c815f1c64aab82e9005200e467a8f9c80c314cc33380110a7255dc02d80af177603445ec85330e2e03fc0648f3f0172012c3af826b035a1f7c5e2883513d21f84299871711362b6c11e8a9900521d4c2ae915080b733e4abb8c31168655dc24f8bd9009614e41ed80610a22148402d8b4908b22eec0d880d11d690186abb849f17b2012c4b88545186255b4233806101f600e40ac815701f1018600884672ada2dc429c83db1862227c5a48061005204b4ae5807f02ae00e413583d9082e125c4fc89ff1a262b7c19a95a50362034415f8bba80c300445a4846716e214e4618889f04ca46dc14c829d05421f6420b94231a361c443858061178a2eec21580d1166636e4120824300ba0e9c06595ca8a8b2f6429c804b1c6d148663a8f6b15dd1166abb8aef0e32563422c449faaee30c424f87d307b2506c334449f8cde55dc69895b6847b226c56a8adb15122a6439584a31bdd02be08280ff0a661c5c05790912c7600a4290803883a309ac21c81d0835319145f24133963218bc0998b49207a359c05088bb1cea161c24f81a92a4e178a0d4c31703520736a6a836282672f640998bd328e6208c5b88b190a720dcc0e68bbb060a13fc56a8d13047a017403a83371a1e37a227fcbaf0a72230c8a7877906922f1211ed1391631073640d81cc8267004458c8bd90a72218411e8b49060a56f42a28bbb0266048420184ff00ea51f2099ce4d0266017403a877504de33a46f4423d80220c5c81e8d670142) (q (ReplayFast.packedGroup 6 0x2a0409088612aa608345d78b970aa2004484183dd0b7e23d42f18645163205b489d8db5047a4e4420d869f1d9504ee4d890b10a661d92099c539004e2ebc47a813b0266189c8ba8c350c5640ac48785e30ed6128c25987e12c4619b43b4413b804e16ac5dd84ff15be252c56e8a81131e2b4c6a68ad51a2604844308baf16e214e41d585bf070e2e5c1ce85b52a021a6409d8bcd07c614ec5e28c8f099a116444f8527053e0d4458c429f95ba2a040b6829f10d63f2436a44598dee009c2d584ff15ba2a0456a8ad30242218429c8baf16e2464c4d6830b08b224d458c8a4902da0a7c99243e38d322e5c2da967d06a319141a8413b8a723eeca8085b514522a244308bbb0df223b48c98a43060a0c2c5a4813b178a1de464784cd180224d44998a49145608e425885990fda1da209dc8ed17761d24027848d0b36196c3318c010ce619dc09d94ec873b2e5c29c8027070e2ebc5b885bf11ea0e7422c8b1902da124c5a4831707c6105c91f846d1ed1124e0b683050112149c6e1823c88db0fbc11e44598c8a19bc2f18c3500ea1daa1f1c3e308b230d420384bd0cde179c88f93ad0cd511663b580ff07a50f8e61b84591016243c1148c34873b1a5c32b80ff0ed630d425e84f6802323c4008429f8ce6531a120ce750e2a090214ec8b72c121834272866d0a01090645d8e7507c61c4c21c843b2b4e52ea11ec6d1224e1a52114c52b045a064e3ae810528d9042e13085de819f0484013c0270926009c48c863d0ee103361ca846c804f14e412080270c7a177c25185e300ba30ec5b885ab177601c45af8229073d009e31e85df096612f42f18c3b01fa30d4487839d06a201d4a93829d0c02009c0858193053e0a6c2ce862f03fa1bac24e80cf019a142c566823c873b177c25984bd0eee447c300429d8d02581a085c90f021606ba120c2410c820a7448c85a90de605fc6878908853b14e412086410b762d241828c3b0bea30ec32083510c8252b433785df00ba01d401484b3221a0a74a9383db1d2e09bc3ba80f9073a15e21a8c66f06a251e2120c63d048224643b8c5a9233a1bcc0959120848314e431e85bb04823934816805d0ee21ddc74a8b7117762d7c114c0d104511dc6816902b0946564a300cc351862009c8e5890e848330ec300863d04822b4c60987710bc61dde88f8777025a10149d683208eef443446886df80460c82300c63d0eee30ec5dd8b1917a62f345a48b970f061be447683050c3e1802120ce652b1209043c186de8eef177c2f1911f04c108a61ee826e81af08a406b477196e22d2458c8b5f1bb22e5a2fac5df094617d23b7cd410e65098611690710cad064e1308831032600223b5c1211a1e243a371c6cf0d331a645cb452d8a5a1b8a3b4cbbb1da22f123b3c37316910c965458d03135e1cb419288c28427312c6048bd8842314e4137833d1bee01c418281b1166608445a44041808201b20a9c41f0425009e41680290bc604b44874025804e009488688170e22100c0a9476589663d6221fc909121a0a840fe843f0cad1d8e29881fc8ebf14ac3ee475d81fe1d6c7cd863e8eb714cc38b87d68d0f1c5472d409f82ee027a0d6c91d0de228142d18cc882a71c142959437045a07f40a981ac8d071a1c34192148bbb1a0c83585dc89df18d427747578e16060c3738a750e860ffc96a474383061d04295947b0e4600a23a0d63b007218cc0fe473b820a056a39ad2990e2214443eb85310a6614ac53a803928f63ca238dcc3115391c1638888530e09156e2ad87d68e1f060c32580e0806f01bc01a80368ddb1f5c54b855b8a5600a2277d09909dd0df625d86b30db5002e387800a8493005c3d89367053e09220d6c039290606b211bc18306fa20a20c8ca8919ba08da0abc1cf002e060c325942726524cc40ab879f0dda1bac0c885a325aa20ca1bec91d0e3620b42ad837c8e4b16bc70b86210ce2368a391c0ff11a204bc8dd85330459164e3c980170c9637840e2968100720a8ca0480c281c3005c7a78f65038a56ec26c8592801718e400b8723013e038401c800b025a371204fc09f0e4718e47b2471b85e60a84ab0470f802e1eac2ce864b0afa1baa382c5310fad1b9e29886e38c5e07f22f7d4b300ea39322cfc3ff080252ca24fc52b03f9119e2058096888741546ab400ba72a002a01bc7b105f200dc2cf8ead1d910df648e86f286d7005c25a80c30bdd020e34c808285330e0c599427d8a7230ec090836b09da1b8c87f8299276633a4b118483021a13043d5874303621f8402e8051205a06a461d849f11ea111c51088c515aa344c5508339113e228c1838309061624e450583fd04fa2f345f587c086d706a49ae853885331b8c87f81a909da22a4456870d2c4656ec6748909121e1b9c382829906fa0dac233844308ba4cda382c36527d638dc22e835c8dcf1b8c27690ff0e1a588c674890f07b61eac26087470362017481681a91876127c51085388dc730ec05c46e194ea0f4a307c6310c1d080645d82011afa0d72307c8bb0f561acc30791e11dce569a36ec5ff2b951b6e31f8656863f1c243c6831e8b13142c2c493208db305ec63746d783f24a92080c92502011b4e08286330cad1b362d0862f0ddd1b0e38286c28d97253401c46c98b52393a363c7a5124a0be40bd8d2d285d127624e91488d871c1c60e46bf8dfe) (ReplayFast.packedGroup 6 0x35346098adb15322afc56a8d131972430c5b883610d8203bc0c3812925721fe43fb82b507e246a459983d1178a1bdc64c43f18aca159c03c43d18a722f4c3c18b71019a0ade3408b18856b2d7c29c861716e255545a491f91bb2309c4d192351b65061e1b08bbb011a03bc5af853900222f4c3c18b97170a185c4608adf12962b4c6098adb15322afc56a8a031a2632e45448b710d8223d415a8187026210748fc82b716660f445e282950dee40cc1f3807124060f7407592551a3a16621e8c8b9029d0ade3c1930905be1d720c3c5390f06185c3609081030d0ad65af85390f06185c5b89555169247e41868125030f18043fb932e81df14e40088bd30f062e5c5c2861711822b7c4a58ad31a9a304c56a8cb91512430c5b887b721a6061c077411587c2115c08a81191ab108864b286a9003e0f420c3c6c116be08845e286f70a721e0c5cb8b850c2e230456f894b15aa280c65c8a89218623d40c3841d23f20f9c038920307ba03ac68e851f08dd061e3608221178a20fc29c8783172e2e1430b88c115a6353486190d315be252c56d8abf15aa344c65c8a890f6e3dbc4b28765030e12ac84083d0844320d438884f3166614e43c18b97170a185c4608ad51a262b82077cb5f0a72185c5b89555169247e418682b7024a3cc41f386a8811b16ac1d5853900222eec5e98783172e2e1430b88c115be252c5698d4d15b62a6455f8ad519722a248618b7106c21edc360808d01de2d241108bc5052a1bdc64c8e9b07e22ccc16f81dd0bea156c15a43f18a721e0c5cb8b850c2e230456d8abf15aa2a2474d8ad31a9a2a6437b90c319322d241d58adf1296344c65c86c111ea08341f88677056a34741678c2712b226fc4ef81e90d4a457495391011632017403f864b072a4f6a1f8c2d724a60fc42fa42b59a9247e435442218a7200445e98783170a185c4608adf12962b4c6a68adb157e2b5465c8b710d8211b445c82b50a02088430085610d4604a495c80790fc201fc2b29299235200e4599843b19f9088629c8131026a053c11040ef80220d845b88bd31776023429c8783172e2e1430b88c115a635346098adb15322b546898cb91512430c0778bc50dee40cc77a8e9b0ed2227c68e8125059e4e92077c3ab0a7200445e98783170a185c4608ad31a9a304c56d8abf15aa28a46898cb915122dc4360846d0416140415a86010d4604a495c80790ff23484047856b099202bc4c9893301de06dc9538e730cb90ad62368011170a14e433e806b23fd02361d585390f062e5c5c2861711822b7c4a58ad31a9a2b6c4a38abf15aa430c3db88f521a60ad45a4876b178a20fc37b85390f062e5c5c2861711822b4c6a690c321a62b7c4a58ad51a2632e4544837f0cee0b3c68e86a912b2277c3528135220221940468ffa8cef14e45cb8b850c2e230456f894b15a6353456a8cb91512430c90191930cee23dc43f476b906a14e43c187b70e921c4423684f316660b7c09a8ab7037a429209ac145026a115215acd4d1826344c65c8a890a721e0c30b86c1056a2f1437b883f0ed2227c68e812512ca0b3c1e84769a63614e215ac7b70e9211b41058ab7083e0ad497340f58e2222e43cf81f901ea39a23a7c2d70e9e47f491a47658b5a47e469092af09561cac2ec806321891d763fc85f5838617d2354cbff12ca309c69084ab1731153e2a6854f1be11a560cb81e886c300441b0853916e22f345c28bd317762d7c3f186f90f0601c42d583dd073e4f448ed469389be34d4292d099180d0d86360801106c217ac29c8bcd170a2f4c5dd87830fc61be42d591dd11860e7c5998adb09560b1c55f8a9917d22f144368753102a1492340c7f70ff2189469c8693114a37fa163c4df0c62301c2e0879f0d6a42642aa952b1a6a30c4ae395a7058e48c41ec45259706165c51a8a4a86d31be460843618d82004447a83610a722dc45e68b8517a62eec8618b970b561be430b8783073e230c8ed84ab14e22b5456d8ad315be04a40df81b71ab232e46898abf1a9a252c29286770cd241d41b446778952185c185835122f225a42adc14523f1101634b8e5887a3291c2ad42cd873a19ac31686570ec614cc2028265020a00e431f8c3107a20b344454599983a147c85d446d8e2211b42cc86330c5e4a8c2498039080e03fc1358e3f0fbe14cc61846739302259420f8092856f0dcc1868f31024a2ada0c3c2b7170a430c5cb8187028a2adc4b28d2128b519b645d839d0a66354a335c62d073a195c29580ff0051166642a88530b32194e31980388c034cbc97087f90beb3f7c439446d8e221664951846c8b3321544298039020a164429587cb28f1156e69084b08a0316bc2558e2a8963165c97d4493902e156a236c1fd0a5614cc61a80290db603fc46844598e162044373890f0e8214ac61a41358d4a04d488044318e121e4c1879129059a09ea1f1c50f073b18b40fe40cf81fe51f2013c8ed118a2b7c4a58ad31a9a304c56a8d13060a082c761903924864e92008c5390022033c40d80271c6e13043d1902d070e231456a8d130861020602f8081017d0d4618489ca81d723c40759670853f106c85a423d92de1aa2099c1b7267900460998bbb00e216ac5af8b7107ba009c27f8ad51a260cdc02e865300e216ac5af8b7107ba009c27f8ad51a260cdc02e85390a4e36c456f894b15ba))) (q (q (ReplayFast.packedGroup 6 0x23d448783db00e241d419a81b12c9e3fcc3d584a3166637c4831851f0a9e47ec0ba40cd82222d7c0088b85172e484c5698d4d15b62a6455f861721862f4c5b88027067e1b045e695ab019a2fac5e286ff0efa3094a288c9920660b741898315029624d416b82df24ad03360888011170a2e5c01387492b562f345af921315be252c56d894715aa344c5e98b71067e01c4901928307ba1c1c6cd833721b60a7c03180cd126624d4599894f137e1e2416f801303d904460088b85172e484c5698d4d15b62a6455f8ad51a26185c8618bd316e2009c02a871d0d8223d409c81110f6e022c5e2805b0efa323c41a9033028a2ccc16f93432352070c2cb8a49149629141a8901d100d051638588110f563b3c5d14111970a430c5cb813924262b4c6a68adb15322afc56a861717a61b045e686b117d62f143be8ac72066309464782dd0222052a09cd21315a6353456d8a99157e2b546898cb90c2e2f4c36084590d622f345f58bc50dfe1df48198e27184a326416e814b05ae0b7c0889451059e04fc0a387e10fce243c97083db028a185c09c8d01220104fe8fd8fde82732ccc9098adf12962b4c6098adb15322b5468986c10be24d3c09f813912d6114c0d083db06723834487805d163233a4325817f06dd052e9098adf12962b4c6a68adb157e2b5465c8617038621cc2fa859723f2291c0a282b312c904460cb833f05ae0b7c34a89bf061624d205ac811199a12d40da40278b7614e402a8011004e02d45b88b85172e2d249098ad515a6344c60980c50f221eac48d40c596be4edcb2740b580aa009c3db871d0d82004447a845901162f145b88b8517a62e5c5a4877d17e2185c1828ad515b62b4c65c8d13157e304c6a69075024a121c6478965148e2a9c02d8835265e153c40385970509016e38588110fb2016c29e408b80aa2044666805b897e2e8a013cb710d82004401395ab2aaa2f345c28bd321862e5c5a48b5f0c2e484c1868ad515b62b4c56f9451135a4a0c65c8ec3157e304c6a6894b23f2377c7528dd9024a023c0468939126a24cc4d289bf0d5a1d3c9a181ea804f00445e68b8517a6430c5cb8b490c2e484c56a8adb15a62a646098d4d004e2fa45e286ff0efa389c3aa8c9917f63bd4725805b11da082c928821880b72d24360922f269d009e0088b85172e484c5698d4d15aa28a46898cb90c2e2d248618bd3179a0eac3a4805b11da082c7618305263641d481c808d004e022c28b86a32572198c04783c68117107c0458152804f484c56a8d13060a41d44768ec315a635341058adf1296304c56d8abf154228a465c86170556009c921808f0fce1454216867923f61f1435190c7054e21c2046c83b21a61264045c969126a28d404784910bf1016e02a8791169200445c2947700b633a4483800301fe05fc097805d1a6e40342ec405b921e052c66640558a722dc402a808d06c20e2c02d8fb9058a2c6202dc76700ab2dc41b0808d030e00444618adb153218c402d8b851776022c45d8055178a02d469384c7018a03be3168608818b2b5437b8b5f11e216bc0388a42816b0d84046808b00aa2f1402d8b5f177600445c28bd3030e18c405a88f1022102d645d862d073a183429991352b4d015605a80ef00a9022e02d8b5f177600445c28361011a061c4618ad318262b6c54c8ad50c622d241868ddf1d4a01fc0e9808b018a2f1437b8d27098e182ca08862c818b48dc06280ef90aa4262045c361011a061c00888c315a6304c02d8b5f16923a940e98ddf061a55545dd8b8515be252c56d8abf15aa344c5448bd30d8220d479880c5178a1bdc0f2883d267e516c07787c908d2022c1f0852281df420411040c589be4b0a02ac0b500aa48da05ac7110569016e1b0808d030e00444618adf12962b6c54c8abf15aa344c65c8a8917a61b040778b85177616bc0c48bc50dee016c062829503a604dc58c86250d0237fc05a8501102a21b4437867d289a11241e14137862e22ec0508c61039903165e28bbb170a03bc1d5818711862b7c4a58add131e2b6c4a38abf15aa344c65c8a890d8223d441e883f06fe044444f90750442031459982df1d463f0c09b806300d208d2062c20d058a2c64312816100d203142808014822320fc37b85af11862b7c4a58ad50bd61b045218b930616044405a8b19058a2ccc16f8ea3065604da05ac5af1a2632e454486811bfe19f47fd405b977606245e28361011a03bc0088b85030e230c5698c1315b62a6455f8ad51a262a245e986c11692087c02d8e9b047a227c83a8263044210841a280b50116374c7fd426391862b6c54c8d271dea2afc56a8d13102a132c3f087f7183a430202dcbbb06c202340c3801111862b6c54c8bd303122f145a4821f170a03bc56f894b15a6304c55f8ad51a262a24360883d04c6227c15b822108421f24234805b068a115414181e5011621948bc945a856f227c00890751709098e461823d8dee16bc56a83051485044641e85af15b62afc56a8a2919722a247b7823d044224d433e84a90cbe04442ed4189977600445c28361011a061c4618adb128e2afc56a8d1319722f4c26f8711058e2ccc0de818903a64b0441a82631be632d415b42b589be199429241878c621dd407c84df0e22154a077c66b10320b32046c5ab011a14e40088bbb17a61e0c5cb8b850c2e230456f894b15a6) (ReplayFast.packedGroup 6 0x32e4689802700e6264c6008dcd12ba2b6c54c8adf0df21a8406380f310863cb4a8f90330be2078c4b58938818f2b745408ad31a9a1a843b9894117fe36fc5269065018d04ae5dd808b178a1de456a8d1319722a240088b8500122ebc3108bcd0df22dc471b8b93004e300403980cda0aa290c18591790bb20cb4a9f408b95aa2a245dd8bcd00122ebc0088b8516e2016c43080cd0256013c2cd8fb91666022c09bc62115aa32e444e8fc1113e2b745408adb128e344c013837b037a00844ae80692a7e33445268953027104ae0088b8500122ebc3108bbb15aa32e4066889d1f82227c56e8a8115b6251c6898bcd16e2016c4308b4906e604ac0138527004225745268953026e1e1c1bd81bd00d254fc66881398ba6113a09bcadd131e2b546898cb9026b38bc12b8b1882572dc45a4837300222e140048baf0c422eec56a8cb9019a22747e0889f15be252c5698d4d1826344c5cb8a150d3e009c2938959184e25940a98f1325ce11540f086c51c65022e37c87ef0115033634b8bcd16e2016c0048011019a013c7dc812b0482554a095c04f1666166c56a8d1319722a245c28baf0c422eec37c90c31486009c8c9830b024330040de91792a7d033634b8add131e00445c28009175e2dc402d80cd116e137c12b86110d222c62066c011170a2eec5e686f916924c6c5cb403f9452175c01f9156811706ec39640739b9a033202dc0090241009e888966e801314e4013807300110156034944d14ae2882013c00900aa2f340088b8516e200245dd86f9004e2f1402d8617172e51ccad58b5f0b5601c41ee812b15aa022c599916d0b864bba095cd1319d6290a02dc011170a2f345dd8027178a016cad58b5f0ef21be42d580712cca2b545448d1314862e4c6e68c012102373a08ac30b22f255ec3974027977600445c28b71004e0024027859b1f722ccc08a88c715aa344c02d8ae116bd045630b844d172d04460de88ed0b5e1be44638bf915aa0c241858a891972300439780b522f103be1c4917081d70bb411340cd9802256205ac5af0cfa59aa013c5390012009c039c91926c9009e01385eb0012004402d95552b5601cc05a8b71170a2d245e68b5f178a0dcc2d7830d0d7e1bfc56389ad114e2ccc55182a915aa27ac50381e501161c741ee8db101d6366c1fa83b9075a09341a78982811700445c2800912322eecb3286130c4a16a43d88b19260a005c26b850d0116131205ac9190c5a10fa039c05b2b5655540138009123200440398b71170a2d245e68b5f0b5e02d4a188bba816b0dcc37c82a9154601fc0e9879709be48dc35a82bc80e722dc48c862d073a195c045849d00e65822045ceaf06ad01ce30886352319009e004891926ca009a02dd4730011009e004802700ab206c9634027801200445b88b8517762e5c5a48bcd0df20dcca39801fab562fdc5af40098a72007c02a80110012009c02d8073011619b45c28fb917a616bc5b88bc516662d7c03894570efa0b7c1ee88f104de514c56a8adb00d6018c38187011a26280c55f90e9126a03ac7b781c28117015400f802700e6016c0048011170a3ee45e98b71179a2f145998b5f17d601c4a2b94690efa0b7c1ee826f15aa2b6c2d885b300d6344c55f81c321d101ce31887910aaa42c410a405b804e002400f805500221eac02d88110e1619b4b27860f121e593426b84db1d5e14d202dce372b5610c45e98b71170a2f345e28b5f00e20f74a2892010b5e2c64029c62d1355009e004801f00aa555401380531d2a016c5a48bc508562cca02dc0091d2a015400f802700a61c2c408863100221eac359890f2c9e1cfc1ed8eaf081a06c425a8f070256016c0458073016a1df475a40b596f64804587408b96fe4804589405b802e0d02029c70b102218c471e879109be22dc0d188532c9e155407784bf0a6a5932013c009003e015400895ab004e3a542dd8b71170a2f4c5a48bcd178a2d7c37f945117e216bc07840278c621e4426f87090aa5002600f8055004e1c2c045805b2ad2002473a92308013051422c90e30e1630d420384bf02aa00245774027819a3ee40668055003e18c401380b5062e0854360801116e22e145e98bcd178a2ccc5f585af17e21df416f8adb157e2a6416e91a91c4e30942b281d30bea04dc33e8052819b015400f8631004e02d418b82150e3a004405d8e37170a2f4c5e68bc517d62c642d786ff11da1df431285e11bfe5144659867906120c2c2428fda81770c5c8108439044d02d645d862d1cea478430640278b76009c05a8027003e015400887ab16e22e145e98b49179a2f145f586ff17e21df41828cb115aa131c24586310c5a0e740778657115203fc61584bf1e0d009e00f863100aa1e440d18555097e30c461a8026816b2f4c5a48bcd178a2ccc5f5955e804f1e4426f8709116e0b1c0d28206803f16ac29c802700aa1b040088b71170a2f4c5cb861724262b5456d8ad315be344c55f8d4d129604445af80cd016a2f143be8139191e02ec59982df003e045409a81ef2352070c2fa93410b2e106c60740bb8f56593c0d88dae803f20fc30b921315a63534647877d15be252c56d8947157e2b5465c82df022a04d44b289a1148e04fc00f83df0962115c144817104461cdc05d87511be904fe4ac813f0a9e05d209cc81116be484c56d8abf15aa344c65c86170d82)) (q (ReplayFast.packedGroup 6 0x4b4c7fd907320964dcc4c18e2f04fd0076002805b00120264aa9800500b6202c42487110fae14ac3ad8193253214446188c3507a633fc36d40058a7200240088065003a016c002881b001200440638b85179a2ebc04086710b5e2d7c56a8ad319721754251820927162f12063c081019a2f1400e8011170a00245d786710b5e2f345b880c7062e0eac02d800510362b5456d8add15be32e46898ac715322a044a585d70baa069c02e84a3029a0c240768e370d361a6405e8b19067e009c06b84171a9240840b4866681af114c228815d01ad03b651488ed0b5e196c01f851906a2265a06bc6990d36035c59982d905a6427a06bc0a10f4a0d7c1ca80d70e8d033600e8011170a00245d786710b5e016c002881b0412128c71b8cca807f16bc65c803e818f00240088065179a020456a8d13197200740088b85169216bc0638bc5060a2b1a063c5af00b6001440d8009002244f410481b109461754338853f121e48cc59e40819c6e231200ec011001201945e6801d0dfe016c0028e37118a2b546898bc5103644f40d88de9233d0076040800500b6002400e8b71019a03b45af8e3700e2554c06388c507ba1e943118ad524020bbc0fa8d13163236c41ca8ee2819b02045cb80f3010200740818bc5172e00448618009175e2dc419f805b000a206c71b88c515aa2b6c5698add15be32e46898a991a9a2a044a580270ee6048403c84cd019a2ccc3c0951502562ffc4b48351203a4194613903b197504ae6f484f8819b1e8c40d86b3019a53c42b486bd0b0608b2090c8c515a635343b98ad51a2632e40138adb15320eac34b86a1019a2ccc3c095151a922ffc4b489530242227c80e9065213e37fc0ec81b30026322a090d20306120c2c146909f1bea0fbc9658e8482072e5c00286b101e756ac0388e372405031e02d800510361e9406383bf2161031e02d80051036195c3d280c701da22ec62e88af0e1a47846c08d6d0c76040c2bf88931d2e243a076c8bb18ba0c5c73a870d23c218fc36d86230872539a063c8bb042a0c7c85886370152338a00ec081000a016c0048b71175e2d241b9922915aa32e468980c7004e03b400e95ab01e22d7a00ec5eb178a2d249148ad318260dcc182848715b62a6456a8d13003a03cc599878112f610ac80e8e0b084221045ff8969213e41944c28ad700020252079c81b0f4a1acc2b4890f07b638941309028803b2f145a48697019a2ccc3c0897b1c16050c2ba801c81db2f145a48baf24522b4c6098373060a121c6a68adb1532206c5cb82430ee6007c076908500f2133444a9435031a1e8c20b80f3115e1c3431f878b1efe1b6a079c8ad1dce30c2076cbc516921a5c0668b3303be1e044bd85f1096d033640d86b6818f00245d78b71169248a456a8d1300b6001440d913d036237a4712408b8af6425a040c0111709001629c805b001200445b88b85175e2eec31080050bca48a46ee8080800b00445c28009175e18845dd8bcd0df22dc402d8ad51972344c00288ed0b5e290c71b802700e60c142cd877901032d240278bc4800b2b745408ad5151200445c28009175e18845dd8bcd0df22dc402d886101164b9471b8005178a1de46e68c0112c2309c4f3808100e6227409b8b33018e2c640668bab169103365998adf12962b6c54c862110c22fec1718db717fe21046598ef5098e132c3d88639002e30741dd8508818f2b744c78ad51a2632e47174073951201cc6008cb90df22e4c0664081970a2b54544862115ba2a04972877900e626046e68c0112ba2b4c6a68adb1532344c65c86f910c2430c5cb910100f21dcc2668fc906a21b54521816502da36fc09b864f1632210c5998b490126005ca8f87b1072a4a045d24005801238dc0088b8516e22ebc3108add1502022c972898f15aa344c65c8bbb179a016c00280f3018e02043c3813481032e145dd8ad51a26227c2938861026e2ccc0278b4901da2b744c78ad51a2618840b680811c1a30642f040f38c422b7454092e5131e2b546898cb9114a095c58c816d1c1a38bc893905c818f2a245c28baf0c422eec5e686f92326290c18280c6800b1d240048e3700222e145b88baf0c422b74540808b25ca263c5698d4d15aa344c65c8a8917762f3437c805b21862e5c7e091eb220201e45af80f3113e149c4ac8a3102421dd42cd8787009e38bc5a48a15025600140db92a709a633441f883db0d9e174c6e987308257023c56a8d130a4e25644e88c27098e2b4c37c91eb0e9238dc56f894b1a9a304c550805b274a123424184c918622ffc3398f131e624b9c22881d323560f6c15e876d0f8a067c3f0857311022442090cb850c422eec56a8cb921863f0456e8a8125ca344c5cb80f3113e149c4ac8a3100f244043a48ad31a9a1be443081371666013c5a48a1521e2048400281b7254e54fc6b085d309a600bc28d4121972e023c56a8d130a4e309c4ac90c315be252c5698d4d182632e45c293a522f2132443f953f17fe19cc199925325cd03ce5448bbb0df2464c521931b018f0c2c5a4804f0b360484599408b95be252c56e898f15b62a6456a8d1319722a240088b8500122ebc3108bbb179a1be45b8805b10c2022c5e287791b9a04ac4778e37004e30040398961026e279c5998e2f1632031c5cb8bab16922fec1718db712ca21042b88cb0818f2b5454487790c42) (ReplayFast.packedGroup 6 0x438c0aa8cc90812102c295849311a655a40d5876282cb00141ed8cc9066a12fc2944163800a298c07f8ce90a41054638580050f56593c0e4815082c30014664840908e21d7c2958ff12c9a08fa0aac70b1cea22ec002838f10223f548718cc90812117440293971985054e2608ff282a3119c871414f8e1620449d940cf800a100c0678656829712741124147800a10bc4ca414580fe074c735409f8142051404f91f109e9051631c8bf282270014201842f14c60c5c70e8f3d132a09ac089810501fe18fc01c881700521c5c3eb858b093d04fe531911f027d008e00288bb028a18ac89a821d0642136c0118231101d0516002838f117618ac40293970dbe08c209fc00514c610bc2018e1d221a179c259800e8273188c09a41378b8222dc0c5814f231a50342998590826b1d8c095c657020a00e207ec0050806243c88682250a6614c43e78c3114ea2652079c8b70e223e1c45784e5063503c63cf8711074502560028a6d17a602540028bbb01e22e14312861716322e5c079926b208a01c400b92b116662f34ad587e323bd03ce00292b1012a184c0788b850c4a2c6407e8b3316920c145dd8bd3179a1f8c8ef80f32b5503f600281ad256208da078c0950c2603c2079c0050806060c48e86f104362814416859d14ea4fb2078c005123a35ca076c1cf082902560028a6d012902c61cd870e812b001495880b1012a001448e80f1170a2f4c5dd8bcd0df203f45e28beb01e6599456a80ed154222742d783e3251103ce0b1838501e62c6207ecbbb17a62f3437c8783012a2e1407880b1000a247407e88c701da04862d781038c5a301a07ec163070a09b458c40f38306543c11340f197762f4c5e687e30f0602545c280050b76231c56a8a891a26157c1b48a71032a47d2066c005088e23d40318ba5066e0a1c1fe40b1800a4ac40588095000a24745de90c317762f145e680ed2cca058c1c280cd163103b60028ad323d63d845af40cd8c9608dc0d640b1812a001405890c325622f4c5dd8783000a2f3406b88c706ca058c1c281f9019a2c6206bc6f915aa2b4c54491eb1ca62d7c9548b32819b001448e879f0436005c0d68297105902c600292b1016100264638ad31a9a082c56a8cb9016a14046098a291a262a241828a4317261bec05781bf0ff20cd419c8ba50e660f942e989390012265c51e86a30795031e2d78f4081632f4c2dd80950d8223d45c28bcd16922e5c8618bbb0df21f8c3c18305118e2b545448cb91a26290c2af83691b9a300447682cf167502560028a6d01620014958891d012a18a445d8f330bbe128c07e91751e7233241b3882d043a00e414d831d08f20d9422d822e812b025400292b1123a3d84ad58447018e03e45de8bd30c7a3fb40388b97177616d43f183b52335031e0588095000a4ac448e8f612b56111c5e9863d018e2ccc7f68071172e4b145dd40c781fa0e84a668b770bc503168a9937b21625332058c0b114da0012058c00525622f4c5e685bb177602c49744095800a24747b092b1121229b448682a12cae3324345944a810316bc65c85d70baa435451488ed01021294129408191da16bc65c8a2921aa175c49c8d95132e486a02dc027007f1a743e486d0804f260c5ff80950865007644292731485004660e83390e3e13ea002c0050a71002665c90d5007d0016004801100ca002471b8027003a016c002880b002223d44628ad519722e145d785af0ce2175425180811c6e231456a8cb9170a2ebc05e8b190b5e19c42ea821700c602d456e8a8116e2069c56d8a99128e344c54487b710c22eec068850114e212a46d88b5f018a00fc44d889f1ac2149c825403f997216bc2ea84a92326350c01f40c5970a2ebc71b821700c61a5c34c869b04822eac5e292b71665022e6338b9681031c2c3d1873e804f14e42dd8005004e007402d800900222e145d780650b5e425c3388ad51972175425187a315f5009e00e805b000a002400888f50a7216ec3db886116e22e145d78bbb1692019427f85af042e19c4068830515aa01ac031846f1cae30641f784ab209625648eb8d60803b001402d8009003a0204013955301160314013870b10161e94359964f0e7e0bf4b2684b50a0614c431d890f0cae054414886bc818b22ec6a3408b804e1c2c40590b10eb614cc42687dd2c9a0f14b27887b1939020629c8b710022016c002801d010200245af80450f4a2e145d78b49018a3164045401d803a14e2040c05b000a202c114800500b6202ca3c401d96e2016c002801d004e1edc4308009002223d45c28baf177601945af80d10102385c5e28ad5151232e46898e372aa601c4293907507ba0cdc86d80631ff6412c7e08bab21850206a128044804f202c0c9822901f60c5c61a83d307ae10ec1328039005214c4112401d8012004403280050f6e016c4308009002223d45b88b85175e2eec5a480d106e648a456a8adf1512344c4a5801d178a1bdc013955516be0f9c186808101e20f746d8889d1a3a11bc133904b1da102060b583e108a5009e37b922915ba2a0456a8d1319722a241b980d10f6e218447a83ab060a009ca2f80c724a22e4c96980811ff641cc82a904b0a92054c11c85710aea32c2063c9db1a3a2582040c373060a48a45698c130686079461f8345090e193456a8a891a26517c65c80270dee2b74540898f24a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d24384879306b2005c0e7809708ce07146f08b9721862854086817d121e03843f08593006a009c5af95ab003e11149418ec3011a11dc16888710b1e1654151803b0c0d009e1128583019d009601180b300122f345a485bb000e1c7404a8bd3004a006c5998ae915b62a64ad88051178900964768305175e2e1403285af042e19c4462806315aa2b4c56e8cb920723b0c5218c131a9a2a0449a83c90182016a011c009179a2d240038095175e2f4c58c90fb15b62a640118b332b62000c5e24023812a2ebc58c90fb15b62a6455f8ad51a2632e431380091692001c38e8bd3041a006c5c28d4f00d2256c1438003178a2fac3be8ef50bba07044d989b920aa59bc4b0401b801209f40034009800e025440880090a42554a004c00716920c142dd8095029e01944628ad51a2605948714007812a2ebc5e9800517761e0c003800900462e140328e1715aa2a240128bcd0fc6394c00d8b33013e430c06b402597a62eec3c18095175e008c5c28e1715aa28a46898a8900ca00240038005088e23d40128b33008a0a64aa981bd0226298c93590130ce2038c69d8b96804b2f4c5dd8783012a2ebc0118b851c2e2b745408ad31a9a2b5465c8a8900ca001400380090722009400b80f500361f84089800507222424487845d02c21c5c38c91a7266d00961c880b3088e02d4338809f01ea2e5c34c8bc51d363bc2011c009000e2f4c5dd8095000a008c5e686f90fc6477459980b700621e7c1c3801a804700240038095000a008c089803e80472f4c5dd8783012a001400483b7070e23045698d4d172e001c5d7939d00fe008caa98403085e0c5ca5181471cd6387445c82048047009c0024009800e2eec04a8baf17a6001458c862721f62b54544800900462f343f18e5300362ccc06b81db2185008e04a8baf163243ec56a8cb900122e1405e8d13070a189c0038bd317760014089955300e20e3c02f80f50035002604a8baf163243ec56a8a89070a189c0038bd3177600140048bcd073e1f8c72984a300362ccc06b88a5094e179c75f80c480132c641c28095175e189c0038bbb17a60014011955300e2002409d801b0fc2243c25384bd1991008e09f800480132c6487d8add15022b4c6a68adb15322afc56a8d1315120e143138783000a083401182db172e16d40439501273a131c03f8009178a1bdca2f8c99099a020a004d4cd11e61b5c21b94c4800f2f4c5dd8783012a2ebc5a485bb0ac60c1456a8a89197200245e6839f0fc6394c1b48b33000e01345c28065004a006cb2a81cf172d01362518cae800f2eec0048bcd17a61e0c04a856315aa2a243f18369036e394c2dd839f15ba263c6898cb916920c145d78b190c4e001c5c28d4f004a59bc08b907325bd00965448dcd1802344c039893f183223bc50680cc800f2c645dd8009179a2f4c3c180950ac62b5454487e306d206dc2dd839f0946394c56e8a8115b62afc5a48305175e16fc00384a70bce3afc88f937b0cae08b42c192d6800f189c3c1903905b619a42de800680132f4c5dd8783012a158c56d894715aa344c5448b49060a16ec47a8025016601345c28009166601140de837b1f860cd45d2806b0469002604a8bbb004a01340328b85001202cc3db8bd30f06158c56e8a8115a635346098adb15322b546898cb915122d2418285bb175e0014223839b01fa2d7c840801700da2e5c8618a1508be3f045e2879f1bc2037c07887e10ff234843828fcd01ba00e4759805d02ee2594780807f230d03c65698c1315b62afc0948dc710dd037e10682d11e264d9c13b8f1680db2d7c840830517a62eec3c18baf0c72073c5e2801b28be087c3fb8d2101ba017403640dd9a6e4a9c394844280db005c1cd80b3088e03741c9807f27ce0aac32b84250d2e1282026c009012a001407e803faaa6009e1d8866f19924432004c0b317a61e0c04a856315b6251c56a8d1319722a245a483050b7623d40048b33008a06f41bd83350236009c5c280650a022e9411a4027812a2d24182800916660dec2dd8bd30f06158c56a8d13037a0cd408d804501662b4c6a68a89175e001422388f50b7e0edc1c38b970d32404c2da90f525a6464c03686fb1fcd00263db8bd30f0602542b18add15022b4c6098ad51a2632e45448b49060a16ec5d78005088e23d40268b8500ca02d42d787250ce2018c72b803f018230640138b97001223c48094027816617ac0e78027119a2f12026c00507361edc04a856315a635345d784471fda0edc5cb939d00fe0ec4322801701be11cc8864025812a03cc01280fd2aa500960798095175e2c643138bd317761e0c2b18ad31a9a304c56a8d1319722a245a483050b7603f45af8db5004a2e146a780691c1a0f9495384fb00be006c395804d095212ac5cb90c3142a4e9202fc0691a72478a026c711026e1e7c26f88b70c6e0baa012cbd317761e0c04a856315aa344c2dd8b1901e603f45af8db5041a2ebc3138ad31a9a304c5a4830501e22e5c5938089084a108c1a3804d004a2f1400d8f811a4100965698d4d15aa2a240028749004a28dc6648dd32709013668985b900be46041d7804c81e72c645e98bbb0f0602542b18ad31a9a2b5465c8b49175e446c05e8b97170a05a459995530c5603cc50c8bc482d32e5c04a8baf0c4e03c600280f122ea006c6648dd282ab001440881670e16) (ReplayFast.packedGroup 6 0x2b5465c8cdd1a26017c94a806d00223d24022c023008a2312036c023000a231456a8cdd26b64a5465c88a3114a0c24185806d22f21de417385d48107001400f808306f2552431081cf175a00fc59240838046001400f88c515aa32e466e8d130106017c94a80110116034c24a82788023228437e80108117008c9018b96810f212439a40118df605bc00840838046007c4628ad519ba32e44528307060a0c241858083010e4a549ad91790baa17643428c1518aa42b4a4e4087800a2d749548b468107166c00288c515aa2294451806d17b101ee01185cf0b8a407c30a401f803e14e2039c2f907360922035c02307f61a3c0358374804f19ec3169035004d01be1fd868f00d6463a036c023151232e466e8b93148646549ad811480c702848f88226803f007c5c240598b6e16e402c406180460fec62d811d04dd01660108959145e24cc2568132803f007c5dd404d81fe3cfc0c940278c5a18c42d492210dd6195c4928148803f007c7a4801f004e013402f805900b72f1437b802311862b545448cdd00562e4c964919526b62d7c4ac905514860c141858b4922f202ec8df872e809b009c02c864b0b52007c02f804d0eea2ca43bc8017260a01845c6850d0b1215f426a8617098a4bdc462855d16d21bac56f889307e605744a5921880b338dc14c805595564c14093835519ed01360118bc5172e1bdc30b9665008b2b545c98044804f007c0028bd9178a2c643bc83850c4a009a025c6310b52488437994052131009e01188c115aa33748ca8cb91cce2e4c02288a111461bdc0b78721004e2c3a022c02311822b5466e91951512399c964895920aa4b4c18591792bf64cf201dc0631181007e29c8b85003e095c481803a807f008c3c381bd00b22b545448cdd1a262e4c8ca935b243a2e944ac9179078100ee00f825700be00ec022804b007e2eea025c5a9003e192c3cb88490e22005c982850d09b2015201fc023007e2184462806715aa2b4c0258a8919ba304c6a6919526b603445cb8b7116922ccc90e922f009901562088ed30989011645c88490e223e5426c81b48077007c01d8257120500ee01f801f10c200ec31a805f1f22011446291f315aa2d547a28054808b007c01f803b00be18d445b8861008a1e6404d84e700b6019e46280639e8a2b5202fc00517b1016e316860c80ab18b414e403f807e38da01dcbbb0076008c7c8801f008a4c1426e806f054901160118f91118a3d5456a83f31512080c5b5904f163d00ee002801f172a2f2c81195e9000a00ec2c2803f8b76009414c403b8d8200fc011800526362d1c1ca803a807f00140118bb90b4a2cc474f88c7022206645fc8ad50fda1fbc1848a891972344c719872f0a3e174c08f8df6807700941e7401f8a722e1401d80d3177600fc01d80230b762f3458c8b490df20c14090801e807f113401d4027804e256201dc03b0a710026200800880772e145dd803b007e16ec2ac8b1901322ccc5a4804525250136057931a8097249442487110f2e16a476b822b18e20bc4014818111121b34329404598b20f3201fcb85004616ec5dd8bcd21862c645a486f9007d009e4628ad51a2632e403492a720aa17643248026807f0c1400f403b807614e45c28023008a50942ac8e37118a2b546898cdd197200fc9ad8b711776430c58c83f300a900fe002803f1771011671b8559009e00c201fc0050ab22c5c74f8b6f19de01a4785403b8a72156401d942505322124388892511721e5c2d485c71f2a45cc2e58897111e087426c81d303fe17cc1688f3f216201ec051817b02b60d74319846b025e017429d804517622de401f8b20808b00145dc8b31007f1e1c0de8ca9252500ee2ac8025053200c60028bd917762ccc5e681bd1559009e011801f00ce0c241859178804b1e5c49282f903f20e841c792f700361d8415e4023800a012a00fc62500d21c9a003c6ff03aa36543df4005800a001a00dc17b086e11fa002c8230009002653a847c800f14e404a80070012006caa981630036002404a9553062e051c5648bd305322ccc5748ad5197200142018789000e2ebc00f8b8500ca16bc33880bd1cae2c64251839106a60a3c3a2817d19d1007e00d8009012a554c18b81471592092c5e9829916662ba456a8aa1000a100c0038153179a23b43588bc517d6374c0fd401b8012001c04a8baf17a600140b38bc5003e006c5c28e0f15a6058c5af8023013e430c0aa938b1799008e04a80070012007c0028bd3175e059c5e2877d003601945c28e0f15aa32e46898adb157e2a640b1807116be2c640a8838500d238349008bcd17d656ac84094510bba0a1c6128959031e415200fcbd3000a02545d780070012059c5e2877d0f56006c5c285af0ce2383c6ff8b19002e027c045401b829e09f2004c007012a2ebc5e98005169216ec0048bcd0046009400d8b33008a554c3c48ae908062b5456d8cb91a262a64ad88bc500a22e140328791003e01744878005080633a40be80ff025d007e1828005088e23d469b826f036206e434193111aed006e0118009179a16ec5a48007012a2f4c002839b003601944628adb157e2a6400f8bc517d61df461281d30f56005c122824703620b4475a912f10dd007e2dd8095003601944628ad31a9a2b6c55f8ad514062e140028023073600940048bcd16920c140038baf17a6)) (q (ReplayFast.packedGroup 6 0xa54ad3925c80fb22941bd807d07d50236406822881070e3c0e8880500721c5c29783bd01061f5a03ec1bd18be443c6e084891265004e3608015002216fc02f801301f22f145e980230dee230c56a8cdd232a2a243fa86191c8e33ec47f9419036e047c22082c8809730c46bf4013800a008c02f80130d8200442df804b010e1de437b88c315aa2a2466e8d1301422dc40158213181218545af87ff00fa013487e86d30cae3944a36862f1692074401c407d80461de44618ad519ba30243ff802b16be0fcc37b8a890142344c1068eef00fa25744e1808d172e18a41b881b720a2290c182832d16920844799843528da0742046c0230ef2230c56d8a9915aa1bdc2da919314860c141a884cd1d523cb40f4404b80260044025808c8143008c40088ff050e1cb204bcd1324963cbc22040378c5222ec18b831d006d023602f86c1002216fc043877911862b543028bcc810f00545e240838fc2032a025c63d25ee51aca364013810e017c00a8b29002245ec56a8a891a262ccc0de801316e218f41b84013a2f62b545448bc5166606f467d8bd3165200ac5af8ad31a9a2b6c54c89470f6e16fc2238925011a004c0258b968027008c54481bd19f61bdc95a8cdd243a46542da8eef148625646138083155e25444f188451ffa004c30f8c8e812b2494a36888f1122168427e408d924a1b4c97f813d0c5e501401c408780be005436080110b7e3e445de8b2922f6477456a86051655020e8198396802b00140118749002200545ec8bbb17ea1e0c3fa861917da2dc456a8adb15a62a2466e802b157e304c2fd88ff16be0fec04185470a964874a0c90e110ea1ccc59988a3055a083c95482e1169227841a19389142205042144083804600145ec8bed15aa00ac5af8cdd0bf62b4c6098adb157e344c54485bf0f06218405c86c10c0a2fd45b887f50e9225640418b3325522d24182808706da21ba043c961156a3cc478b8eff108d020e0de907723ba128c45191d706f6370405040638e2239d2027c0230ff619fc7164037a132182200ac0050046018c5d78bbb17a62f6404a80110b7e020c1068099009e02bc1a48f91179a2d245cb855115aa2b4c56e91f31eaa1be41828cdd1826263c1f983f907f64a0c5218e8116e216e43448037002a256402c8b19164e284449980a3222610a415982b112e9020e011800500c62ebc5dd8bd317b2025400885bf1666166caa981bd22ee2b545448cdd232a187490e895d145a3b1c04380b480c700140118011012a2f4c5ec8103172e018c04c8097011a02ec7c88b191ea238c2031c00500222eec5e98bd91666020c5b880632731030636980bd8e0a560205dc0110da631bc3cc80970c7a16a405e862f007207dc1778d351af202ec1d3824709e2537205ec6eb0292195a05dd4250f3218f42d486e50da631bc45c86870c7e042a05ac2e90fc23e4438888490f2e1f64638889105760bea031c7e11f221c4442487d90f2e16a403188930582501a057c79906b6398426f8c7904be196431140878fc2021c7c840a3804606dc38f809f8652376c521409597760014011809f00222f645e98099009e3e445e68b490df20c1405780a316e2084c57989af0b6a0252057c00517b22ebc1a48cdf1ded025604a8b968147023400840958f3218f42d486e50b820254349409f9776001401180110b7e2f64599859b037a45dc56a8a8919ba3bbc8ca921d12ba28b404f8ec681432c6402e8e48813f00145ec8b3322ee2b5466e8a891a2606f404f8b7106e2185433a863d175d027e011800517b22ccc8bb8ad5151215045e68bd319ba48748ca8eef184e25444b089e712b22b6c4a38d13037a111c7fe801301a6020c6e08b97175e475c023409b823a047c19e40978c7a16a43cc801701b2143425e84750051025663c940d18dd023609e86d925ed020e3cb863d040651ac00c8c6f070213f476b40638b521e5c4474011802214e202dc0230b5e007200fc00501710046002801f01722e145dd801f0022008c02f8bd317ea2dc2022c299070a018c58c4011803e004402d80451775016e00f801101f216ec14c83851632192c0c1809f04e2509c00b836f172e01fc02e85ad0c2e15bc6ab84c7094614142ce85a3007217dc014812d05fd011607c805f008a189430b8b1900b62e5a008c03f00222eea01fc5bb05320e1445c83a103f21c54389838d1631004600f80110106040c02f867b0c3203b401f8b2c810700140088617003e0afc2ac82510fea1e0c5f68619007e2b5433d85cd16462a24015876f0e5615143cf839b169e06c437a93cd01ea055c38282f30e850046011801f118a2b5466e80110206017c022867b030e09e2008c023003e231456a8d1319ba32e4041805f008a4654240878300224c6c5c84083803e231456a805f008a00ac2bc878325522d6200fc01f0a7101ce13a8f78806f01b4039803680db0e3c0414045918a2b5465c8d1319ba4a5402280119146004200fcb851776007c0368e370b760a64046837907665522046c023003e01b41b28e370b760a64041838500be2ebc5e28b1901161de437b83b321864b4a045c0230d0a0c9c19189491841020e2c683a080db2e145dd801f00da18845d7406d8046007c03688c515aa344c66e8cb900be54bc94a8f9101160044041408b9146020e068804480db007c0418065118a) (ReplayFast.packedGroup 6 0x4bc5e28b8500be14e45af8071005627e456a85a90f4601642ab8b71242603bc3258b97166618b481a80170caa2d2405580291d4a072417a81d322c901665c2853900be00ac56a87a307d2011c02c8b9721862f3430b86ff118e02841fa878113d601a45998c8316320be40d893cc80b324943d185a9001a05ec31986ee808f24943169220806751ec014825d035d003e0028c3b025d002617c8101124a51ec35c882b03021b34004400d90120252002c539175e001400780470112017c071805c800b2ebc02f8861008e001403288c515aa3d145c24005825e003c002806700ae011c3c687090112231456a8cdd001a2e140718bcd2186380c30d80590fe20cac14586c3013d003645b8d5d001a29d435780330c6e0292044d54904ae0de2033c0052aa5015e02b8ac920f90016097800f0f1a1c2443080470112231456a8ad315ba32e466e8c131a9a2a045c280e3013238e430d805906220fe40a68bcd16be1f843f892a909d62d240688067000903468618b97142a045407093a4800b0014052cd5d02550226aa4815f06f1011e0978051001f14e4007804700be2ebc071806500bb03645b8404780ba003c097871d10c2111c5e28b8500be2ebc0718b332aa6019484b878102162b5456d8add022603cc65c894715322a0414583db029a011c5e683ed249654541408c2720aa41744f182e480bb14e4007812f0e3a2f145c2805f175e038c0329143212e427406c8b5f15aa2b4c56e8b7119723374550831118262a04052861b05160f6c0a68047179a1bfc14093df2496284451c905500b616c4861805d169207941a19389028210a40178843049e0342023c8610f6e4bac2a4854d0d9e175434b85af008d01ce0268aef0fb21f5c376875b04d614c42008f2a80bb10bc9358072808f01342c885330a6230c4370400f8a7204bc0078047178a017c5b88b3307e603bc56a8cdd01721f84816838709821e8c87585e7036201745104047801e04bc0448387118a2f1402f8baf172e2cccaa987810a262f3437f83ed008e03c40998242808f2b5466e80471ded04ce3d18137115203c63d184c11d324094456870d0c0618fc56481cb07fe0f5a007c089070e231456a8d1319ba003c09787a500be2ebc5b8802b07e6185405c8b5f0cea1f841be86b30976095431f822d0b061af46e8815901e2572a044d02d025d003e02f812f001e1e9410684c103522bec8168387118a2b545698add182635344c78bc5175e2c645e68b9716922c9c37f80891ece0c141a3809f01c207942dc8418801f04bc3d2838f026610bc18b8135001e0e1c26084ed118a13dc5d78bcd172e0d3409b88a90e1a296c31f878a826f34bc17e882b01fe456a007c7a50e16202457d86b30976130c281800f22b504d618b842f071e1e9445d926b100a296c9cb8d4709763cdc4158401074a3b841ea413396be00ac56a910881cf039c56a412f802614e201bc037085e008c27095f6824310bc71140a9a16602a2011c317117612e418e8d7c800f008c003401d8046007208fc023064903960118190800b0014072411d80463bba08dc0230935045e0118660822b008c7614113804638b2088c0230631043601193388217008c73340fd80462fd207dc0231ca103e6002849481eb008c44240a5800a0292079c02318b503c600285fe81db001421e40e3800a5882070c0232505037e011920e81bb008c98d40d98046367a06bc02321b1034e0118f8c81a3008c2a140cf80464d6a066c02328a1032e011921a8193008c90140c5804617ea05dc0231ea902e60118c08816b00148e140a98046267a051c023135d028601189ac813f008c521408d800a125a043c0230cb5020e011866280fb00142094059804623f2025c0230f7d012601188fe806307f409a85330a5609ac02540139776001400980b9002a2f1401180050062004c00885bf0ef2230c56a8cdd17b22ebc5b8802b0c3a028c30a821316be19d4026822d0cae14cc2988c310092188c01c8dd102b22bbc36e4049800a2b545ec802b16be0fcc07d826b16920f6420b844a806300140118013002a004402f80870ef21bdc4618ad5151233740508baf0c3a028c4ac80310aa22e5c0248c4b0e5a23fc0db809e8093258455a895d0ef2230c5698d4d15b62a6456a86f710c216fc3db80590046290c64c80c906a100c63bc80a311862b5466e861d00562d7c37b8a8901422b4c6098adb1532251c018804900fa2ccc0468b49085e22ec18b80831b0a2f340e988432a3d023679881e7052901f637b81bd2569012601186f70ef2230c56a8a4315123374050861d0146258455a8a1713b225745168959005616fc0248f89091212b2024c0230dee1de44618ad5148617ac4be8b5f15a6304c56d8a991a262a2443085bf0f6e096403e8b3301062d24046841714ea0d0c155856103ca01244228f19127102363bc8447015210a41a182ab03ca01248288939009a0234241871a81531edc51a86f710c200b44228753091e1342041c42f117612e4054946d010500c618280311692189c057d26b1631028e01187ff0d1238b2018c305169210bc181877911862b6c54c89470dee25744b08c2706a22ad424195f7166600c40de92b5090622ec3bc88c315b62a640518bff09963aa469381d3106a0d8c7d495a681471edc45d8861026200b4a3688451f52))) (q (q (ReplayFast.packedGroup 6 0xde45d83a8800f2a840028beb2b9a2f340ea80070616025a014c009003200ec5f88ad51542001431681fd0a1e00a4ae680d3179900a6316865701fe04e424f86e70065008e06280df019e309a006cbf115aa337406288bb085e0c5cafb831d006e008c2419099170a138406f80cf0c12184c4ae8351001a00a201dc019178a039c5f840398da600d6373803880530e3c21788050a5a008a012c39b03061d5c48584010e45002e1cd8183001500660028bd280171eac005401792c225744dc81c11b8224e2007c1e51dea0d1c0428f6e801b19ec84e805a8013007c002c0050b5614e400280090b760a640b3806c801314e40048005070a0a6471b80551631002629c8005070a2c6400285bb001238dc00681a9070e003c02f8bc5175e2e1407c90c3179a022c37f80a301422bcc527861b0662175a007c299024e07c43d282f9279a005c1ac81a9070e2184385880900be2f145d78b8501f22e5c861800f00323d1434c8a5d14fa42148ac86e300fe131c2c7836b0a0d003e5cb805f03e23fc45af800f0056597c01d869914ba1d2c8ac4019808e2bea007c75f2c9a00a429991a7018500360028299070a38dc2dd801116321ec405b40098a7200149ae80050b7638dc1d98298800b0024039800f0032001402f853916e22e5c5c28b491c86337c73d4005803200340978003001201cc00780c700322d245c28b97004a0eac097800d0f1a1d24002804b00ae2f3401a8697155500d602f83050a72185c037867b006a29747dd8f27011e131c2d48269094637c406b8a4f0e0e288c2468086806b19ec1828a29013e00d433d8cdd022a4ea404040358f72021a00cc00f00e6002400c80350ab2017c29c804d16e1010e33d8e06806b009400c800d025e00143c6804311721c242d4864b08c6174401a809d0876299c39c40438e12348c5f783951d723db2012c073001e006e0338538803304bc002800d124a006c021817b004a00642d482a32162019421b870905fa50bca3d82f7005203dc1e94065800a04bc006801b00e6003c2ac800900ca017a021c78d0e1200d66378042803724940c18391144a01d401a8437013a006c23d80db05ee04b4084807c80eb22e43c6870918de00e419d93bf0b4207fc271888f234e20ac8dd80da80e7001400680730d6a301a039c12f18de38f2006c00d0a71013684380d8801b01340068009000a04bc61d805f16e201665cb8b850c2e01ca026c009000a04bc026805f0b5230ec5c2867b0b5e381c02c8b1880e719ec06c40598c621ad40bc86ea809b00345e2805f16e20fcc0048005025e30ec5c2867b0b5e390c70380f301b22bcc58c878113de2ccc02680eb179a2d2407686ff060a01ea026c6310f4616a4385880900e651b415787d7112600e42c082330a15003602c8009000a04bc5e2804d172e00343638b330f0216d402f85a90f4630ec5c2867b0c2e576c6ff88c709462c64569826915563534202400d978a2e5c2da805f124a1e8c61d800d170a2f3433d86ff00ea2c645548dff149e1e040508b33060a040417c8b4928f610bc660407580be30ec5c2867b0f4616a45cb8aab0096190c2c38b3304d21e0425195da809b0014026812e80b3016429c40738f46351202cc059000a04bc61d806780be2d7c5c28b9700564f8a032cb5f163248145c24059825e00140268c3b00b201762ab805e80b304bc002804d187600245e2805f16be01c45c28b711ea200ac33d811b030a27e43a687810d762ccc0758b48809b18c42d4892525e61ba40c0909910560bc43644009801214e2021c8b9296100260978009000a010c369804d0b5231bc3c6870900b2006415182fd00ae0d2c01480ff044a017432b405998de016401c84eb1a6a2024415881d02950166a2e862f0a5a07cc36d404d809a05e431985a918f50136637804d0f1a1c242d4864b0ba2016417e834b00ae00a432a822500bb18bc29b40598c9616a4637878d0e12348c982801709ba143401c81f709d60bbc39e8576809b1b4c492878d18de01340c08058809b24943c68c6f009a0166415888f1122169c73e404d924a100436686ca80972494080947b081d010e0048005025e017c5af802b15aa012c5cb8ced24262c640218b8480970024081800480873f1c32080430bc641fc4fe8075047500260048538808f12fc25a947b22b6048407f8bc30c7d009e55086ab0095002602c800f000a1b04097871d178a2e1402f800916e20fcc0138b972186067430b921301b202ec56a8adb15a62b7c3478d13153235344a58047179a1bfc3f993df0502492c06e8985136e29cc184830b06a2133403c92170286024c35384e919321e040e040478fc21c7443087b70e161b9c3a08ec125d614ac299803904ee4d043198029082e0a4c36d402796e20014097862d004e27e456a88c51186527c07786130eea2c6459985a9206a19549828017169220ac26d80ab00520bd40e488930ae6074c165931f25ce13bc08284170169009e316805f16e2337430a8657009a2f340138d1300be2d2407683050b92492a004c05f170a2f1438e805d179a002437f8b330f02011c5cb90c30c2e231c56a8adb15a62b7465c924b153235344c783090616545464c90c3172e017c5c286c104062c645548069192e1a349598fdb269e458202ec70b10121b9c53a80730da651b202cc00f000a) (ReplayFast.packedGroup 6 0x11a40798eb500c2337455f8a991826252c06280b9090e1fec003895d184e3bd44db8bff0382077c09191a880130024002800100be16ac5e28bd316e2004c07e877d28ae0fcc56a8adb15be03cc66e8d1300562a644a580c501722d7c3f095cd0ff60c5c3858007001a2e1433d868f0dce25743a08533001e2e5c819802506a20754b39400f8e1618b433581390db64a7c0e38f9c801b00042d5800517a62dc402f83f30efa03cca2b8adf12962b5466e80c501721fec00395cd00562d7c5698c1315b62a646898013006e2e5c006806107ee026c18582df05ae0682006c00116e200145e9945715b62a643be85ab00be0fcc0798adf12962b5466e80c501721fec0039033002625741a883990bd1001e65b84650232309a000c53900be000401f8007000a00243608001088e005438e8011002e2f4c58c8b971666187c676878901aa2b545698add16be32e466e8d4d131e031400790c3170a00340118c9700d2042c06f89a3256600840b98a2f017e12bc001807f090645842178a670d2e1b6a00bc0170022001c0028bd3172e2ccc2da8ae90f12035456a804f1972337451480c5023a008449f8a411332003c5c286170cf649149238e451976032c19581110a3a1a8c2b640178012060c0088001000a2f4c599878901aa2d7c00b8b49000a2f4c0088b3315d22b54689878901f60c1466e80c515a6304c56d8abf01aa2d7c0038b970002005400486c100a22e140118125003a2ffc7988034803b001c5cb8b850c2e430c0028bd300222ccc5748ad31a9a1e2400480010ac24ae40948a7500fe1f84ae680bd0c661cea00bc391117233cc084807703fe14b48d340118022000400a800716322e5c6768ad500562d7c95480028023000400a80b10011001e00383650b760a64000800903ae07e40088647043a08044568c94800f001c000815f0029001e003800f163200345c2400f8002014400a40078002040c004400180be2f1400c80010b76002414c8385000e003c0578b970b6a005c0148bba802f1df437b87f5023e2bcc0248323065e02a2007c001070a0a642dd80090052002400c80010b7601140038b970b6a2d7c0388bbb0dee1fd40508650800f00041c282990b76002458c8107001200042dd800705320e1458c842f00321df4002801117761bdc3fa80e515760ec40078beb10de0b44180947b24bd003e01c86e7060200ca003c001070a0e0c00c877d0b760cfc0048b5f00e22c640158a9515aa23040298b9728aa2e140208bbb0dee1fd46bd8af315ea2a2c051901719f617b42db85b9036e4e0c6924001978a001c01d83ab00261c7400c8009088e1df45f88ad515b62b4c66e8d1314522a6460980c5001e013c08e802f12b225740138a39172e16d48198351003a033404f802d007a000442b8b48800300044ae8351127e25fc4b089b9184e284c58d81c1004a005c04780311a6d00f6000895d06a224fc4bf89611372309c50983ab0e3a111c10681c1004a005c19c8b85007a00c40d48afe808306a458c40318082461c2144027801e001c00c8b9717e22b5466e811d0efa013c0628c2700322fc456a8013004e0022017c4470d82004c1d58bf115aa337408e877d009e03145698d4d15b62a6455f8a29067e0c5c2178b970b6a309c4ac895d1426274451c802f166600c481981d506a224e4066825b005a109c02186a317fe0b540ee82b8808716d43be8035191e133c30f87590bfa051458c403597fe0b542fa402d8b6a00b435280e90a3a020a018c8352a9e3dbc7d4870b0d4a34cc08b8265170a18f4190402f97e22b5466e811d018a1df4027801312ba309c2da8adb1532344c38e820d004e40cc1a8801d0002005c014c1071631009e41a954f1ede1c2c352811718762e12007c01917e22b4c609800700760eac223800f16662e5c0138b4912f60c141bb80911de610aa013c007172e003c599801917e22b5466e80c515b62a6465c877d0076004c38e8009062e10bc0058b85019e037c0118617004228bc01381d520663074257887e804f20d4aa78f6f058604c401a400f80322fc456a8cdd018a344c3be800700261c74004820d172e003c5a480fb18762e1406f80dd0e020092007c0090032004c01d8007172e08345f88ad519ba031456d8a991a2632e43be871d062e10bc0058b8501be185c0079033021a00964b0895d13720d440648703183a070419c400f906a553c1618038801730ec0044007978a002401d8025000e17ac1d58019088e1df45f8804f15aa2b6c5698cdd1532304c062811d00162ccc4bd8b4903be309c1828343142628cc0a084291de600bc230400b97e22b5466e811d018a2b4c6098adb1532344c3be804f00261c741068b49060a03d40078b19001618d42cf8026801f0c14613877d001e005a013c5bf041a1c740598027082e2d244b0893f060a26e44bf8343008207940e08d36804f18a40c1839b25aa17ba012cbc5001218b401d800700322fc456a802516662d2401383050856105c018402580322fc456a8cdd018a2b4c6098adb1532344c3be80090c5a00ec00380130e3a08345a4830501f6009c0128c3b16322e144ad80df004625840078272804f00145f595cd179a1bfc0134007800e2f12006c5af0085001e01d926b0012004c00c877d17e22b5456d8cdd153203140068029023a013c5998b19000e)) (q (ReplayFast.packedGroup 3 0x4c003815f00050036004800f001a002c02c400f800a0044007819b1665003e007831700221dd400680071172000471b80130e12001418781f917de3ae41b1810f07b22d2c13d80a70fa61642007c00b001a003a008c00b001a00240008e37000e00144618ad519ba02e43f0800f003e0304ae6400f800238dc00d400d800238dc009800b001e00643c48011001a2cca008cb33000e0004136805c801f001c0008e3700261c244618ad5005639d45af400b800238dc0058012801b001c0028063086100260008b70800f14e40028001001215ec009871d00be2f145e98b7116921df4a2b83f3060a2b5456d8ad315be) (ReplayFast.packedGroup 2 0x29c805f000238dc0028009001a002c0018bd3000e1e241f98b85172e2d2430b9213033a037418280bb15aa01ac68980ad2769001e0048005000238dc4618ad519ba02e43f08d1307e6000c005800d000e023400f8067170a01645a495cd060a02f486d86332cf1000e00680011c6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h59 h63 h64 h90 h100 h105 h110 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u26 := (R (R (R Z4062 u63 63) u90 90) u127 127)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2771,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z3589,Z942,Z942⟩,Z1510,Z2202⟩,⟨⟨Z477,Z2894,Z477,Z477⟩,⟨(R u6 Z1069 6),Z3762,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,Z2339⟩,⟨⟨Z618,(R (R Z3181 u58 58) u64 64),Z618,Z618⟩,⟨(R Z1214 u72 72),Z4018,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u100 Z1842 100),(R u57 Z2502 57)⟩,⟨⟨Z781,Z3422,Z781,Z781⟩,⟨(R u26 Z1389 26),Z4120,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u71 Z1997 71),Z2656⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2793,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z976,Z3619,Z976,Z976⟩,Z1540,Z2235⟩,⟨⟨Z510,(R u57 Z2926 57),Z510,Z510⟩,⟨(R u70 Z1103 70),Z3803,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1687 u105 105),Z2389⟩,⟨⟨Z656,Z3308,Z656,Z656⟩,⟨(R Z1263 u90 90),Z4037,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1879,Z2547⟩,⟨⟨(R u65 Z826 65),Z3469,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1421,(R (R Z4139 u63 63) u127 127),Z1421,Z1421⟩,Z2045,Z2684⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2818,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z999,Z3670,Z999,Z999⟩,(R Z1584 u127 127),Z2262⟩,⟨⟨Z551,(R (R (R Z3073 u58 58) u59 59) u64 64),Z551,Z551⟩,⟨(R u71 Z1146 71),Z3830,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1733 100),Z2435⟩,⟨⟨(R u7 Z703 7),Z3328,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1339,Z4072,Z1339,Z1339⟩,(R u6 Z1914 6),(R Z2589 u122 122)⟩,⟨⟨(R Z868 u2 2),Z3501,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1456,Z4155,Z1456,Z1456⟩,Z2118,Z2722⟩⟩,⟨⟨⟨Z428,Z2859,Z428,Z428⟩,⟨Z1035,Z3721,Z1035,Z1035⟩,Z1619,Z2301⟩,⟨⟨Z579,(R Z3102 u122 122),Z579,Z579⟩,⟨(R Z1184 u8 8),Z3865,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1783,Z2470⟩,⟨⟨Z745,Z3378,Z745,Z745⟩,⟨Z1373,Z4091,Z1373,Z1373⟩,Z1958,Z2632⟩,⟨⟨Z909,Z3545,Z909,Z909⟩,Z1484,(R (R Z2165 u105 105) u110 110),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z949 u67 67),Z3598,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1522,(R Z2217 u105 105)⟩,⟨⟨Z484,Z2901,Z484,Z484⟩,⟨(R u6 Z1076 6),Z3776,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1649 1),Z2343⟩,⟨⟨(R Z627 u69 69),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4023,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R u100 Z1849 100),(R u121 Z2516 121)⟩,⟨⟨(R Z789 u72 72),Z3432,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1393,Z4124,Z1393,Z1393⟩,(R u71 Z2003 71),Z2665⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2800,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z980,Z3629,Z980,Z980⟩,(R Z1558 u63 63),Z2250⟩,⟨⟨Z519,(R u121 Z2936 121),Z519,Z519⟩,⟨(R u7 Z1116 7),Z3811,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,(R Z2407 u63 63)⟩,⟨⟨(R u70 Z670 70),(R Z3312 u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u26 Z1274 26),Z4042,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1884,Z2560⟩,⟨⟨(R u65 Z834 65),Z3473,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1427 u90 90),Z4143,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u100 Z2054 100),Z2688⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2833,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1003,Z3690,Z1003,Z1003⟩,Z1589,(R u100 Z2266 100)⟩,⟨⟨Z556,(R (R Z3078 u58 58) u64 64),Z556,Z556⟩,⟨(R u71 Z1153 71),Z3837,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1757,Z2446⟩,⟨⟨(R u71 Z714 71),Z3337,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1347 u59 59),(R (R Z4076 u63 63) u127 127),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),Z2594⟩,⟨⟨Z884,Z3510,Z884,Z884⟩,⟨Z1462,Z4159,Z1462,Z1462⟩,Z2124,Z2726⟩⟩,⟨⟨⟨(R u26 Z437 26),Z2871,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨Z1043,Z3735,Z1043,Z1043⟩,Z1623,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z593,(R u57 Z3111 57),Z593,Z593⟩,⟨Z1191,Z3871,Z1191,Z1191⟩,(R Z1798 u67 67),(R Z2482 u110 110)⟩,⟨⟨Z752,Z3385,Z752,Z752⟩,⟨(R u26 Z1377 26),Z4096,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u7 Z1968 7),Z2641⟩,⟨⟨(R Z919 u3 3),Z3551,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u26 Z1488 26),(R (R Z2169 u110 110) u122 122),Z2757⟩⟩⟩,⟨⟨⟨⟨Z141,Z2784,Z141,Z141⟩,⟨Z957,Z3606,Z957,Z957⟩,(R Z1530 u90 90),(R Z2222 u105 105)⟩,⟨⟨Z493,Z2907,Z493,Z493⟩,⟨(R u70 Z1089 70),Z3783,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1656 1),Z2351⟩,⟨⟨(R u6 Z638 6),(R (R Z3210 u110 110) u122 122),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u57 Z1232 57),Z4027,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1857,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z798 1),Z3439,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1407,Z4128,Z1407,Z1407⟩,Z2013,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2804,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z986,Z3642,Z986,Z986⟩,Z1562,(R u100 Z2254 100)⟩,⟨⟨(R Z526 u67 67),(R u121 Z3027 121),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u7 Z1124 7),Z3820,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1720 100),Z2412⟩,⟨⟨Z686,Z3317,Z686,Z686⟩,⟨(R u26 Z1281 26),Z4046,(R u26 Z1281 26),(R u26 Z1281 26)⟩,Z1892,(R Z2566 u58 58)⟩,⟨⟨Z845,Z3483,Z845,Z845⟩,⟨Z1432,Z4147,Z1432,Z1432⟩,(R u57 Z2072 57),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2839,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3708,Z1019,Z1019⟩,(R Z1609 u64 64),Z2276⟩,⟨⟨Z567,Z3088,Z567,Z567⟩,⟨Z1163,Z3854,Z1163,Z1163⟩,(R (R Z1768 u3 3) u36 36),(R Z2458 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3352,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1353,Z4081,Z1353,Z1353⟩,Z1926,Z2613⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3517,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,⟨(R Z1476 u125 125),Z4163,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2132,Z2738⟩⟩,⟨⟨⟨Z451,(R Z2883 u64 64),Z451,Z451⟩,⟨(R Z1053 u69 69),Z3749,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,Z2330⟩,⟨⟨(R Z602 u5 5),(R u57 Z3124 57),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1198,Z3875,Z1198,Z1198⟩,(R u100 Z1829 100),Z2486⟩,⟨⟨(R Z761 u8 8),Z3401,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1381,(R (R Z4101 u63 63) u127 127),Z1381,Z1381⟩,(R u7 Z1976 7),Z2645⟩,⟨⟨Z926,Z3568,Z926,Z926⟩,(R u26 Z1493 26),Z2188,Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2788,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z972,Z3613,Z972,Z972⟩,Z1535,Z2227⟩,⟨⟨Z503,Z2911,Z503,Z503⟩,⟨(R u70 Z1097 70),Z3789,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨(R u6 Z648 6),Z3304,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u121 Z1257 121),(R (R Z4031 u63 63) u127 127),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1869,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z811 1),Z3446,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1411,Z4132,Z1411,Z1411⟩,(R (R Z2034 u8 8) u36 36),Z2680⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2809,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z992,Z3661,Z992,Z992⟩,Z1571,(R u100 Z2258 100)⟩,⟨⟨Z531,(R u121 Z3040 121),Z531,Z531⟩,⟨Z1132,Z3826,Z1132,Z1132⟩,Z1725,Z2421⟩,⟨⟨(R u7 Z695 7),Z3321,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R u26 Z1293 26) u58 58),Z4066,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R Z1902 u69 69),Z2580⟩,⟨⟨(R u26 Z856 26),Z3495,(R u26 Z856 26),(R u26 Z856 26)⟩,⟨Z1450,Z4151,Z1450,Z1450⟩,(R u57 Z2080 57),Z2706⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z2854 u127 127),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1028 u5 5),Z3715,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1615,Z2294⟩,⟨⟨Z575,Z3098,Z575,Z575⟩,⟨Z1174,Z3861,Z1174,Z1174⟩,(R u100 Z1775 100),Z2466⟩,⟨⟨(R u71 Z732 71),Z3372,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1369,Z4086,Z1369,Z1369⟩,(R u70 Z1944 70),(R Z2619 u59 59)⟩,⟨⟨Z902,Z3524,Z902,Z902⟩,⟨(R Z1480 u125 125),(R (R Z4167 u63 63) u127 127),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2141 u58 58),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z2888,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨(R u6 Z1060 6),Z3757,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1635,Z2334⟩,⟨⟨Z610,Z3167,Z610,Z610⟩,⟨Z1207,Z3879,Z1207,Z1207⟩,(R u100 Z1836 100),(R u57 Z2493 57)⟩,⟨⟨Z772,Z3412,Z772,Z772⟩,⟨Z1385,Z4116,Z1385,Z1385⟩,(R u71 Z1988 71),Z2649⟩,⟨⟨Z933,Z3574,Z933,Z933⟩,(R u26 Z1499 26),(R Z2194 u59 59),Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z945 u67 67),Z3591,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1511,Z2203⟩,⟨⟨Z478,Z2896,Z478,Z478⟩,⟨(R u6 Z1071 6),Z3763,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1640,Z2340⟩,⟨⟨Z619,(R Z3183 u58 58),Z619,Z619⟩,⟨Z1216,Z4019,Z1216,Z1216⟩,(R u100 Z1846 100),(R u57 Z2503 57)⟩,⟨⟨Z784,Z3424,Z784,Z784⟩,⟨(R u26 Z1390 26),Z4121,(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u71 Z1999 71),Z2658⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2794,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3620,Z977,Z977⟩,Z1545,Z2236⟩,⟨⟨Z512,(R u57 Z2927 57),Z512,Z512⟩,⟨Z1105,Z3805,Z1105,Z1105⟩,Z1693,Z2393⟩,⟨⟨(R u70 Z661 70),Z3309,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u26 Z1270 26),Z4038,(R u26 Z1270 26),(R u26 Z1270 26)⟩,Z1880,Z2548⟩,⟨⟨(R u65 Z828 65),Z3470,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1422 u90 90),Z4140,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u100 Z2048 100),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2819,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1000,Z3677,Z1000,Z1000⟩,(R Z1585 u127 127),(R u100 Z2263 100)⟩,⟨⟨Z552,(R (R (R Z3074 u58 58) u59 59) u64 64),Z552,Z552⟩,⟨(R u71 Z1148 71),Z3831,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1736,Z2437⟩,⟨⟨(R u7 Z704 7),Z3331,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1344 u59 59),Z4073,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1915 6),(R Z2591 u122 122)⟩,⟨⟨Z872,Z3505,Z872,Z872⟩,⟨Z1457,Z4156,Z1457,Z1457⟩,Z2119,Z2723⟩⟩,⟨⟨⟨(R u26 Z431 26),Z2862,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨Z1037,Z3722,Z1037,Z1037⟩,Z1620,Z2302⟩,⟨⟨Z580,Z3103,Z580,Z580⟩,⟨(R Z1186 u8 8),Z3866,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1784,Z2471⟩,⟨⟨Z746,Z3380,Z746,Z746⟩,⟨Z1374,Z4092,Z1374,Z1374⟩,(R u7 Z1962 7),Z2637⟩,⟨⟨Z911,Z3546,Z911,Z911⟩,Z1485,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2781,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z950 u67 67),Z3601,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1523,(R Z2218 u105 105)⟩,⟨⟨Z486,Z2903,Z486,Z486⟩,⟨(R u6 Z1077 6),Z3778,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1650 1),Z2345⟩,⟨⟨(R Z628 u69 69),(R (R Z3206 u122 122) u125 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4024,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u100 Z1850 100),(R u121 Z2519 121)⟩,⟨⟨(R Z790 u72 72),Z3433,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1394,Z4125,Z1394,Z1394⟩,(R u71 Z2004 71),(R Z2673 u36 36)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2801,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z3632,Z982,Z982⟩,(R Z1559 u63 63),(R u100 Z2251 100)⟩,⟨⟨(R Z521 u67 67),(R u121 Z2938 121),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1118 7),Z3816,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R Z2408 u63 63)⟩,⟨⟨(R u70 Z673 70),(R Z3313 u127 127),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u26 Z1275 26),Z4043,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1886,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z835 65),Z3475,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1428,Z4144,Z1428,Z1428⟩,(R Z2061 u72 72),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2835,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1004,Z3691,Z1004,Z1004⟩,Z1590,(R u100 Z2267 100)⟩,⟨⟨Z561,Z3083,Z561,Z561⟩,⟨(R u71 Z1155 71),Z3839,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1758,Z2450⟩,⟨⟨(R u71 Z720 71),Z3339,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1349,Z4077,Z1349,Z1349⟩,(R u6 Z1923 6),Z2597⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3512,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,⟨Z1466,Z4160,Z1466,Z1466⟩,Z2126,Z2729⟩⟩,⟨⟨⟨(R u26 Z440 26),Z2875,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨Z1045,Z3737,Z1045,Z1045⟩,Z1624,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z596,(R u57 Z3112 57),Z596,Z596⟩,⟨Z1193,Z3872,Z1193,Z1193⟩,(R u100 Z1826 100),(R Z2483 u110 110)⟩,⟨⟨Z755,Z3386,Z755,Z755⟩,⟨(R u26 Z1378 26),Z4097,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u7 Z1971 7),Z2642⟩,⟨⟨(R Z921 u3 3),Z3563,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1490,Z2170,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2785,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z961,Z3608,Z961,Z961⟩,(R Z1532 u90 90),Z2223⟩,⟨⟨(R Z495 u3 3),Z2908,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1091 70),Z3784,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),Z2353⟩,⟨⟨(R u6 Z642 6),Z3301,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u57 Z1234 57),Z4028,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1858,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z802 1),Z3441,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1408,Z4129,Z1408,Z1408⟩,Z2019,Z2677⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2805,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z3644,Z989,Z989⟩,Z1563,Z2255⟩,⟨⟨Z527,(R u121 Z3028 121),Z527,Z527⟩,⟨(R u7 Z1127 7),Z3823,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1721 100),Z2413⟩,⟨⟨(R u7 Z688 7),Z3318,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u26 Z1286 26),(R (R Z4047 u63 63) u127 127),(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z1895,(R Z2567 u58 58)⟩,⟨⟨(R u26 Z847 26),Z3488,(R u26 Z847 26),(R u26 Z847 26)⟩,⟨Z1434,Z4148,Z1434,Z1434⟩,(R u57 Z2074 57),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2844,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1022,Z3710,Z1022,Z1022⟩,(R Z1610 u64 64),Z2281⟩,⟨⟨Z569,Z3095,Z569,Z569⟩,⟨Z1168,Z3858,Z1168,Z1168⟩,(R (R Z1769 u3 3) u36 36),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3353,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1366,Z4082,Z1366,Z1366⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨Z898,Z3519,Z898,Z898⟩,⟨(R Z1477 u125 125),(R (R Z4164 u63 63) u127 127),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2135,Z2742⟩⟩,⟨⟨⟨Z454,(R Z2884 u64 64),Z454,Z454⟩,⟨(R Z1054 u69 69),Z3750,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1629,Z2331⟩,⟨⟨(R Z604 u5 5),(R Z3129 u63 63),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1200,Z3876,Z1200,Z1200⟩,(R u100 Z1830 100),(R Z2487 u110 110)⟩,⟨⟨(R Z763 u8 8),Z3403,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1382,Z4113,Z1382,Z1382⟩,(R u7 Z1977 7),Z2646⟩,⟨⟨Z928,Z3569,Z928,Z928⟩,(R u26 Z1494 26),(R Z2191 u59 59),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2790,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z3614,Z973,Z973⟩,Z1536,Z2229⟩,⟨⟨Z504,(R u57 Z2923 57),Z504,Z504⟩,⟨(R u70 Z1099 70),Z3791,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1676 65),Z2384⟩,⟨⟨(R u6 Z650 6),Z3305,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u121 Z1258 121),Z4033,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1874 u5 5),Z2537⟩,⟨⟨Z814,Z3456,Z814,Z814⟩,⟨Z1418,Z4135,Z1418,Z1418⟩,(R u100 Z2038 100),(R u100 Z2681 100)⟩⟩,⟨⟨⟨Z368,Z2810,Z368,Z368⟩,⟨Z994,Z3663,Z994,Z994⟩,Z1572,Z2259⟩,⟨⟨Z532,(R u121 Z3041 121),Z532,Z532⟩,⟨(R u71 Z1139 71),Z3827,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z697 7),Z3323,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R u26 Z1294 26) u58 58),Z4068,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1905,Z2583⟩,⟨⟨Z858,Z3496,Z858,Z858⟩,⟨Z1451,(R (R Z4152 u63 63) u127 127),Z1451,Z1451⟩,(R u57 Z2081 57),Z2707⟩⟩,⟨⟨⟨(R Z417 u105 105),(R Z2856 u127 127),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1029 u5 5),Z3716,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1616,Z2297⟩,⟨⟨Z576,(R Z3099 u122 122),Z576,Z576⟩,⟨Z1176,Z3862,Z1176,Z1176⟩,(R u100 Z1777 100),Z2467⟩,⟨⟨Z735,Z3373,Z735,Z735⟩,⟨Z1370,Z4087,Z1370,Z1370⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨Z903,Z3531,Z903,Z903⟩,Z1481,(R Z2142 u58 58),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z2890,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u6 Z1063 6),Z3758,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1636,Z2335⟩,⟨⟨Z612,Z3168,Z612,Z612⟩,⟨(R Z1210 u72 72),Z3881,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u100 Z1837 100),(R u57 Z2496 57)⟩,⟨⟨Z775,Z3413,Z775,Z775⟩,⟨(R u26 Z1386 26),Z4117,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u71 Z1991 71),Z2651⟩,⟨⟨Z935,Z3575,Z935,Z935⟩,(R u26 Z1500 26),(R Z2195 u59 59),Z2767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2777,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z947 u67 67),Z3593,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1516,Z2213⟩,⟨⟨Z480,Z2899,Z480,Z480⟩,⟨(R u6 Z1073 6),Z3764,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨Z622,(R (R Z3184 u58 58) u64 64),Z622,Z622⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4021,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R u100 Z1847 100),(R u57 Z2505 57)⟩,⟨⟨(R Z786 u72 72),Z3425,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R u26 Z1391 26),(R (R Z4122 u63 63) u127 127),(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u71 Z2000 71),Z2660⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2796,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3623,Z978,Z978⟩,Z1546,Z2239⟩,⟨⟨Z513,(R u57 Z2928 57),Z513,Z513⟩,⟨Z1110,Z3806,Z1110,Z1110⟩,Z1698,Z2395⟩,⟨⟨(R u70 Z664 70),Z3310,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u26 Z1271 26),Z4040,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1881,Z2551⟩,⟨⟨(R u65 Z830 65),Z3471,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1423 u90 90),Z4141,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u100 Z2049 100),Z2686⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z2830 u63 63),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z3682,Z1001,Z1001⟩,(R Z1586 u127 127),(R u100 Z2264 100)⟩,⟨⟨Z553,(R (R (R Z3075 u58 58) u59 59) u64 64),Z553,Z553⟩,⟨(R u71 Z1150 71),Z3833,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1744 u66 66),Z2439⟩,⟨⟨(R u7 Z706 7),Z3333,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1345 u59 59),Z4074,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1918 6),(R Z2592 u122 122)⟩,⟨⟨Z875,Z3508,Z875,Z875⟩,⟨Z1459,(R (R Z4157 u63 63) u127 127),Z1459,Z1459⟩,Z2121,Z2724⟩⟩,⟨⟨⟨(R u26 Z433 26),Z2863,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1039,Z3724,Z1039,Z1039⟩,Z1621,Z2317⟩,⟨⟨Z590,(R Z3104 u122 122),Z590,Z590⟩,⟨(R Z1187 u8 8),Z3867,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1786,Z2480⟩,⟨⟨Z749,Z3382,Z749,Z749⟩,⟨Z1375,Z4094,Z1375,Z1375⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨Z913,Z3547,Z913,Z913⟩,(R u26 Z1486 26),(R (R Z2167 u105 105) u122 122),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z3602,Z951,Z951⟩,(R Z1528 u90 90),(R Z2219 u105 105)⟩,⟨⟨Z487,Z2905,Z487,Z487⟩,⟨Z1079,Z3780,Z1079,Z1079⟩,(R u1 Z1653 1),Z2346⟩,⟨⟨Z633,(R (R (R Z3207 u110 110) u122 122) u125 125),Z633,Z633⟩,⟨(R u57 Z1229 57),Z4025,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1851 100),(R u121 Z2522 121)⟩,⟨⟨Z792,Z3434,Z792,Z792⟩,⟨Z1395,Z4126,Z1395,Z1395⟩,Z2005,Z2674⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2802,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z983,Z3635,Z983,Z983⟩,(R Z1560 u63 63),Z2252⟩,⟨⟨(R Z522 u67 67),(R u121 Z2943 121),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1120 7),Z3817,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1715 u2 2) u36 36),Z2409⟩,⟨⟨(R u70 Z676 70),(R Z3314 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u26 Z1277 26),Z4044,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1889,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z837 65),Z3477,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1430,Z4145,Z1430,Z1430⟩,(R u57 Z2067 57),(R u100 Z2690 100)⟩⟩,⟨⟨⟨Z391,Z2836,Z391,Z391⟩,⟨Z1013,Z3696,Z1013,Z1013⟩,Z1595,Z2268⟩,⟨⟨Z564,Z3085,Z564,Z564⟩,⟨(R u71 Z1156 71),Z3840,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2453⟩,⟨⟨(R u71 Z721 71),Z3341,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1350,Z4079,Z1350,Z1350⟩,(R u6 Z1924 6),Z2598⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3514,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,⟨Z1468,(R (R Z4161 u63 63) u127 127),Z1468,Z1468⟩,Z2128,Z2732⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z2880 u64 64),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1048,Z3739,Z1048,Z1048⟩,Z1625,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z599,(R u57 Z3122 57),Z599,Z599⟩,⟨Z1194,Z3873,Z1194,Z1194⟩,(R u100 Z1827 100),(R Z2484 u110 110)⟩,⟨⟨Z758,Z3388,Z758,Z758⟩,⟨(R u26 Z1379 26),Z4099,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u7 Z1973 7),Z2643⟩,⟨⟨(R Z924 u3 3),Z3564,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1491,Z2172,Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2786,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z963,Z3610,Z963,Z963⟩,(R Z1533 u90 90),Z2224⟩,⟨⟨(R Z496 u3 3),Z2909,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1093 70),Z3786,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1661,Z2354⟩,⟨⟨(R u6 Z644 6),Z3302,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u57 Z1235 57),Z4029,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z804 1),Z3443,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1409,Z4130,Z1409,Z1409⟩,Z2025,Z2678⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2806,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z3645,Z990,Z990⟩,Z1565,Z2256⟩,⟨⟨Z528,(R u121 Z3029 121),Z528,Z528⟩,⟨(R u7 Z1129 7),Z3824,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1722 100),Z2415⟩,⟨⟨(R u7 Z691 7),Z3319,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R u26 Z1291 26) u58 58),Z4063,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R Z1900 u69 69),Z2570⟩,⟨⟨Z849,Z3489,Z849,Z849⟩,⟨Z1437,Z4149,Z1437,Z1437⟩,(R u57 Z2076 57),Z2695⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2845,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),Z3712,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1612 u64 64),Z2283⟩,⟨⟨Z570,Z3096,Z570,Z570⟩,⟨Z1170,Z3859,Z1170,Z1170⟩,(R u100 Z1773 100),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3357,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1367,Z4083,Z1367,Z1367⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨Z899,Z3521,Z899,Z899⟩,⟨(R Z1478 u125 125),Z4165,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2138 u58 58),Z2745⟩⟩,⟨⟨⟨Z460,(R Z2885 u64 64),Z460,Z460⟩,⟨(R Z1055 u69 69),Z3752,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1633,Z2332⟩,⟨⟨Z607,Z3158,Z607,Z607⟩,⟨Z1202,Z3877,Z1202,Z1202⟩,(R u100 Z1832 100),Z2488⟩,⟨⟨Z769,Z3405,Z769,Z769⟩,⟨Z1383,Z4114,Z1383,Z1383⟩,(R u7 Z1978 7),Z2647⟩,⟨⟨Z929,Z3570,Z929,Z929⟩,Z1496,Z2192,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2791,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z974,Z3615,Z974,Z974⟩,Z1537,Z2230⟩,⟨⟨Z506,(R u57 Z2924 57),Z506,Z506⟩,⟨(R u70 Z1100 70),Z3799,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨(R u6 Z651 6),Z3306,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u121 Z1260 121),Z4034,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1875 u5 5),Z2541⟩,⟨⟨(R u65 Z821 65),Z3465,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1419,Z4137,Z1419,Z1419⟩,(R u100 Z2042 100),Z2682⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2812,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z995,Z3665,Z995,Z995⟩,(R Z1582 u127 127),(R u100 Z2260 100)⟩,⟨⟨Z548,(R Z3050 u127 127),Z548,Z548⟩,⟨(R u71 Z1142 71),Z3828,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1730 100),(R Z2433 u127 127)⟩,⟨⟨(R u7 Z700 7),Z3325,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R u26 Z1295 26) u58 58),Z4069,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u6 Z1909 6),Z2586⟩,⟨⟨(R u26 Z860 26),Z3498,(R u26 Z860 26),(R u26 Z860 26)⟩,⟨Z1453,Z4153,Z1453,Z1453⟩,(R u57 Z2083 57),Z2712⟩⟩,⟨⟨⟨Z421,(R Z2857 u127 127),Z421,Z421⟩,⟨Z1032,Z3718,Z1032,Z1032⟩,Z1617,Z2298⟩,⟨⟨Z577,(R Z3100 u122 122),Z577,Z577⟩,⟨Z1178,Z3863,Z1178,Z1178⟩,(R u100 Z1778 100),Z2468⟩,⟨⟨Z739,Z3375,Z739,Z739⟩,⟨Z1371,Z4088,Z1371,Z1371⟩,(R u70 Z1950 70),Z2625⟩,⟨⟨Z905,Z3539,Z905,Z905⟩,(R u26 Z1482 26),(R Z2143 u58 58),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z2891,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u6 Z1065 6),Z3759,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1637,Z2336⟩,⟨⟨Z613,(R (R Z3179 u58 58) u64 64),Z613,Z613⟩,⟨(R Z1212 u72 72),Z4015,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u100 Z1839 100),(R u57 Z2497 57)⟩,⟨⟨Z777,Z3415,Z777,Z777⟩,⟨(R u26 Z1387 26),Z4118,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u71 Z1993 71),Z2652⟩,⟨⟨Z937,Z3578,Z937,Z937⟩,Z1505,(R Z2196 u59 59),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2778,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z948 u67 67),Z3596,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1517,Z2214⟩,⟨⟨Z481,Z2900,Z481,Z481⟩,⟨(R u6 Z1074 6),Z3775,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨Z625,Z3199,Z625,Z625⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4022,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u100 Z1848 100),(R u57 Z2506 57)⟩,⟨⟨(R Z787 u72 72),Z3427,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1392,Z4123,Z1392,Z1392⟩,(R u71 Z2002 71),Z2662⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2797,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z3627,Z979,Z979⟩,(R Z1557 u63 63),Z2242⟩,⟨⟨Z516,(R (R (R u57 Z2929 57) u58 58) u59 59),Z516,Z516⟩,⟨(R u7 Z1113 7),Z3810,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,(R Z2406 u63 63)⟩,⟨⟨(R u70 Z667 70),(R Z3311 u127 127),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u26 Z1272 26),Z4041,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1883,Z2557⟩,⟨⟨(R u65 Z832 65),Z3472,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1424 u90 90),Z4142,(R Z1424 u90 90),(R Z1424 u90 90)⟩,Z2051,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z2832 u63 63),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1002,Z3689,Z1002,Z1002⟩,Z1587,Z2265⟩,⟨⟨Z554,(R (R Z3076 u58 58) u59 59),Z554,Z554⟩,⟨(R u71 Z1152 71),Z3835,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,Z2444⟩,⟨⟨Z709,Z3335,Z709,Z709⟩,⟨(R Z1346 u59 59),Z4075,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1920 6),(R Z2593 u122 122)⟩,⟨⟨Z878,Z3509,Z878,Z878⟩,⟨Z1460,Z4158,Z1460,Z1460⟩,Z2122,Z2725⟩⟩,⟨⟨⟨Z434,Z2865,Z434,Z434⟩,⟨Z1041,Z3733,Z1041,Z1041⟩,Z1622,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z592,(R u57 Z3110 57),Z592,Z592⟩,⟨Z1190,Z3868,Z1190,Z1190⟩,Z1789,Z2481⟩,⟨⟨Z751,Z3384,Z751,Z751⟩,⟨(R u26 Z1376 26),Z4095,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u7 Z1967 7),Z2640⟩,⟨⟨Z916,Z3550,Z916,Z916⟩,(R u26 Z1487 26),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2783,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z952,Z3603,Z952,Z952⟩,(R Z1529 u90 90),(R Z2220 u105 105)⟩,⟨⟨Z490,Z2906,Z490,Z490⟩,⟨(R u70 Z1086 70),Z3782,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),Z2348⟩,⟨⟨(R u6 Z635 6),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u57 Z1231 57),Z4026,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z795 1),Z3437,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1406,Z4127,Z1406,Z1406⟩,Z2011,Z2675⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2803,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z985,Z3641,Z985,Z985⟩,Z1561,Z2253⟩,⟨⟨(R Z525 u67 67),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u7 Z1122 7),Z3818,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1716 u2 2) u36 36),Z2410⟩,⟨⟨(R Z682 u110 110),(R Z3315 u127 127),(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u26 Z1280 26),Z4045,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z1890,(R Z2565 u58 58)⟩,⟨⟨Z840,Z3479,Z840,Z840⟩,⟨Z1431,(R (R Z4146 u63 63) u127 127),Z1431,Z1431⟩,(R u57 Z2070 57),Z2691⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2838,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1017,Z3707,Z1017,Z1017⟩,Z1601,(R u100 Z2269 100)⟩,⟨⟨Z565,Z3087,Z565,Z565⟩,⟨Z1158,Z3841,Z1158,Z1158⟩,Z1763,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3351,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1351,Z4080,Z1351,Z1351⟩,(R u6 Z1925 6),Z2604⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3515,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,⟨Z1471,Z4162,Z1471,Z1471⟩,Z2130,Z2736⟩⟩,⟨⟨⟨Z448,(R Z2881 u64 64),Z448,Z448⟩,⟨(R Z1051 u69 69),Z3746,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1626,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z601 u5 5),(R u57 Z3123 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1196,Z3874,Z1196,Z1196⟩,(R u100 Z1828 100),(R Z2485 u110 110)⟩,⟨⟨(R Z760 u8 8),Z3390,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1380,Z4100,Z1380,Z1380⟩,(R u7 Z1974 7),Z2644⟩,⟨⟨Z925,Z3566,Z925,Z925⟩,(R u26 Z1492 26),Z2179,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2787,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z970,Z3611,Z970,Z970⟩,Z1534,Z2226⟩,⟨⟨Z501,Z2910,Z501,Z501⟩,⟨(R u70 Z1095 70),Z3787,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R u6 Z647 6),Z3303,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u121 Z1255 121),Z4030,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1866,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z806 1),Z3445,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1410,(R (R Z4131 u63 63) u127 127),Z1410,Z1410⟩,(R (R Z2033 u8 8) u36 36),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2807,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,Z3651,Z991,Z991⟩,Z1566,(R u100 Z2257 100)⟩,⟨⟨Z529,(R u121 Z3039 121),Z529,Z529⟩,⟨(R u7 Z1130 7),Z3825,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1724,Z2419⟩,⟨⟨(R u7 Z694 7),Z3320,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R u26 Z1292 26) u58 58),Z4064,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨(R u26 Z854 26),Z3491,(R u26 Z854 26),(R u26 Z854 26)⟩,⟨Z1449,Z4150,Z1449,Z1449⟩,(R u57 Z2078 57),Z2700⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z2853 u127 127),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1027 u5 5),Z3713,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1613 u64 64),Z2289⟩,⟨⟨Z574,Z3097,Z574,Z574⟩,⟨Z1172,Z3860,Z1172,Z1172⟩,(R u100 Z1774 100),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3359,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1368,Z4084,Z1368,Z1368⟩,(R u70 Z1941 70),(R Z2618 u59 59)⟩,⟨⟨Z900,Z3522,Z900,Z900⟩,⟨(R Z1479 u125 125),(R (R Z4166 u63 63) u127 127),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2140 u58 58),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z2887,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨Z1057,Z3756,Z1057,Z1057⟩,Z1634,Z2333⟩,⟨⟨Z609,Z3166,Z609,Z609⟩,⟨Z1204,Z3878,Z1204,Z1204⟩,(R u100 Z1834 100),(R u57 Z2490 57)⟩,⟨⟨Z771,Z3410,Z771,Z771⟩,⟨Z1384,Z4115,Z1384,Z1384⟩,Z1979,Z2648⟩,⟨⟨Z931,Z3572,Z931,Z931⟩,Z1497,(R Z2193 u59 59),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2792,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z975,Z3616,Z975,Z975⟩,Z1539,Z2233⟩,⟨⟨Z507,(R u57 Z2925 57),Z507,Z507⟩,⟨(R u70 Z1102 70),Z3801,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),Z2387⟩,⟨⟨(R u6 Z653 6),Z3307,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u121 Z1261 121),Z4035,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1876 u5 5),Z2545⟩,⟨⟨(R u65 Z824 65),Z3467,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1420,Z4138,Z1420,Z1420⟩,(R u100 Z2043 100),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2813,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z998,Z3666,Z998,Z998⟩,(R Z1583 u127 127),Z2261⟩,⟨⟨Z550,Z3052,Z550,Z550⟩,⟨(R u71 Z1144 71),Z3829,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1731 100),(R Z2434 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3327,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1322,Z4070,Z1322,Z1322⟩,(R u6 Z1912 6),(R Z2588 u122 122)⟩,⟨⟨(R u26 Z863 26),Z3500,(R u26 Z863 26),(R u26 Z863 26)⟩,⟨Z1454,Z4154,Z1454,Z1454⟩,Z2117,Z2721⟩⟩,⟨⟨⟨(R u26 Z424 26),(R Z2858 u127 127),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z1034,Z3719,Z1034,Z1034⟩,Z1618,Z2299⟩,⟨⟨Z578,(R Z3101 u122 122),Z578,Z578⟩,⟨Z1181,Z3864,Z1181,Z1181⟩,(R u100 Z1780 100),Z2469⟩,⟨⟨Z743,Z3376,Z743,Z743⟩,⟨Z1372,(R (R Z4089 u63 63) u127 127),Z1372,Z1372⟩,(R Z1952 u110 110),Z2629⟩,⟨⟨Z907,Z3540,Z907,Z907⟩,Z1483,(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z474,Z2893,Z474,Z474⟩,⟨(R u6 Z1067 6),Z3760,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1638,Z2337⟩,⟨⟨Z616,(R (R Z3180 u58 58) u64 64),Z616,Z616⟩,⟨(R Z1213 u72 72),Z4017,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u100 Z1841 100),(R u57 Z2499 57)⟩,⟨⟨Z778,Z3417,Z778,Z778⟩,⟨(R u26 Z1388 26),Z4119,(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u71 Z1994 71),Z2654⟩,⟨⟨Z939,Z3579,Z939,Z939⟩,Z1509,Z2201,Z2770⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
