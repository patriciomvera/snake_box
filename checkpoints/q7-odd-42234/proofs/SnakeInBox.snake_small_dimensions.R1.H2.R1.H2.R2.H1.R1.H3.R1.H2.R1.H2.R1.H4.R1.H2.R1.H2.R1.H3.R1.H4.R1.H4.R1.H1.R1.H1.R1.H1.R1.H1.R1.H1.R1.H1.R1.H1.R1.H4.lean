import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132506789224625) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 3416479) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260913) (lf 16980287693)) (node (node (lf 47832447049751) (lf 141304224751809) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (lf 56630687883331) (lf 15772459235)) (node (node (lf 4093911069) (lf 3326245) (lf 4093911069) (lf 4093911069)) (lf 101167016476820) (lf 6375989319) (lf 66528037642341)) (node (node (lf 6644097059) (lf 3473751) (lf 6644097059) (lf 6644097059)) (lf 33539064487963) (lf 135804116066455) (lf 132507057873101))) (node (node (node (lf 1417373) (lf 1859763) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 131951596797976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 12913148743045081579550)) (node (node (lf 963870386017198226) (lf 3227907) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 62125695688745) (lf 126458199326806) (lf 62125695688745) (lf 62125695688745)) (lf 5973270537) (lf 13134568226422339960868)) (node (node (lf 4228128799) (lf 3244337) (lf 4228128799) (lf 4228128799)) (lf 135802505339063) (lf 6510223439) (lf 136905372803301)) (node (node (lf 1315075283132653602) (lf 3514795) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738222026797) (lf 66526426882073) (lf 8855504637150434525356))) (node (node (node (lf 3422740499) (lf 141303956299961) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 1585320401457250336)) (node (node (lf 88520954912905) (lf 3326221) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 1835104) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 61029808136231)) (node (node (lf 14966841503) (lf 3375425) (lf 14966841503) (lf 14966841503)) (lf 66524816023607) (lf 5704933443) (lf 131407546245323)) (node (node (lf 30239321546787) (lf 3441003) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 136903762043033) (lf 132507192090799))) (node (node (node (lf 86321931657363) (lf 8255266875) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 11953940565911115702338) (lf 15101206689)) (node (node (lf 120407194837147) (lf 3473689) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (lf 7315497029) (lf 9076870068535266394278)) (node (node (lf 106113677910169) (lf 3244363) (lf 106113677910169) (lf 106113677910169)) (lf 101717107875993) (lf 14564368533) (lf 68726792478821)) (node (node (lf 127005875314855) (lf 3424627) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 14698504347) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1335443) (lf 9445818464107209818288) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 3539325) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 1135030266031145116)) (node (node (lf 87421443301523) (lf 141303956250849) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 10537361557) (lf 3408169) (lf 10537361557) (lf 10537361557)) (lf 31339772698647) (lf 14027448519) (lf 66527500738601)) (node (node (lf 12013838499) (lf 3391835) (lf 12013838499) (lf 12013838499)) (lf 94905178115550791936065562) (lf 1108004270018969750) (lf 130307900350637))) (node (node (node (lf 385055) (lf 16712130743) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 100066832859176) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 123710025162959)) (node (node (lf 13745439023113) (lf 3449251) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446957) (lf 138552827412566) (lf 62126769446957) (lf 62126769446957)) (lf 12101532535098593296452) (lf 125909316706469)) (node (node (lf 4228112407) (lf 3359031) (lf 4228112407) (lf 4228112407)) (lf 105015642841239) (lf 7583965261) (lf 1117024664621465828)) (node (node (lf 11342749859) (lf 3391845) (lf 11342749859) (lf 11342749859)) (lf 68723570860061) (lf 8120901717) (lf 1957999))) (node (node (node (lf 10134659219) (lf 141303956185273) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 116560447045686) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235375299) (lf 15101321425)) (node (node (lf 7969714099905612644488) (lf 3260687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026328744) (lf 136354743648356) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120410416439491) (lf 13208364209916567142438)) (node (node (lf 35736342749209) (lf 3522881) (lf 35736342749209) (lf 35736342749209)) (lf 35737953443865) (lf 5839151123) (lf 131407411765419)) (node (node (lf 56628540153895) (lf 3211631) (lf 56628540153895) (lf 56628540153895)) (lf 16980123837) (lf 136904298930329) (lf 131407411994799))) (node (node (node (lf 14295408787) (lf 208915598884972) (lf 14295408787) (lf 14295408787)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 1859683)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388627) (lf 2031736) (lf 12282388627) (lf 12282388627)) (lf 15906480331) (lf 9076870067985174806694)) (node (node (lf 123708011454621) (lf 3342673) (lf 123708011454621) (lf 123708011454621)) (lf 12953526425) (lf 1761367) (lf 68726792478765)) (node (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 16980386011) (lf 132507192107241)))) (node (node (node (node (lf 2751668233) (lf 1007699) (lf 2751668233) (lf 2751668233)) (node (lf 128105521160359) (lf 102264782405656) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 53332690034775)) (node (node (lf 118208171548823) (lf 1157563659344281824) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 126457663250626) (lf 8634112179769926238370)) (node (node (lf 12684894365) (lf 3522857) (lf 12684894365) (lf 12684894365)) (lf 11437260579666835947558) (lf 14966972619) (lf 7584161833)) (node (node (lf 15235080355) (lf 3277151) (lf 15235080355) (lf 15235080355)) (lf 105015911211163) (lf 5973401685) (lf 132507057823949))) (node (node (node (lf 1695903) (lf 1117028512710705334) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 117659019165736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 1008928926708973774)) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11216124835161333678124) (lf 138553095848026) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1663051) (lf 130307497435301)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925158) (lf 132505178595533) (lf 1117024664621449384)) (node (node (lf 15369281699) (lf 3539301) (lf 15369281699) (lf 15369281699)) (lf 11658900734477227884572) (lf 6510288921) (lf 62129856897103))) (node (node (node (lf 12013723795) (lf 1153058410315186360) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 126456051843126) (lf 3288703013) (lf 3288703013)) (lf 6778560579) (lf 123710025179297)) (node (node (lf 7969822190145161560200) (lf 3227925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 131407277777095)) (node (node (lf 53328528777241) (lf 3227975) (lf 53328528777241) (lf 53328528777241)) (lf 11511056563710617518104) (lf 1744981) (lf 1071986469458493610)) (node (node (lf 10846928735012546469922) (lf 3375473) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 16980091037) (lf 1117015867454554264) (lf 1080995317645164718))) (node (node (node (lf 954848893111279762) (lf 208915598770236) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125358554316997) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 3277089) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685041829) (lf 1679557) (lf 7047274597)) (node (node (lf 1008911880453079196) (lf 3391829) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 16711622809) (lf 103366625961301253300994070) (lf 68727060930637)) (node (node (lf 1035927981531660455) (lf 3449251) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 105015911309487) (lf 14698586269) (lf 132507192074449)))) (node (node (node (node (lf 368669) (lf 679987) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 119856968712216) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744817) (lf 53332690001951)) (node (node (lf 118209782145171) (lf 3162371) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 1736788) (lf 16040583343) (lf 16040583343)) (lf 7047012421) (lf 13134568226422340206660)) (node (node (lf 1548445) (lf 3506477) (lf 1548445) (lf 1548445)) (lf 11437260579116744491030) (lf 16040845519) (lf 128108608659625)) (node (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (lf 855787295844155546) (lf 66526963769431) (lf 139104127590605))) (node (node (node (lf 1543675923) (lf 206716306915384) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 1843297)) (node (node (lf 84122774184073) (lf 3195149) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 128657893703776) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 12819095707) (lf 3391803) (lf 12819095707) (lf 12819095707)) (lf 9076653868811560468630) (lf 131955422773452) (lf 59930565173323)) (node (node (lf 15369347237) (lf 3457383) (lf 15369347237) (lf 15369347237)) (lf 139101174472891) (lf 136903762043093) (lf 13503521126143666798638))) (node (node (node (lf 46730922074131) (lf 8389615723) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 138550679928886) (lf 7315365933) (lf 7315365933)) (lf 5704884293) (lf 15101272273)) (node (node (lf 50031738707987) (lf 3277079) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 135805726941351)) (node (node (lf 10625756950164884652056) (lf 3457353) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 16711622839) (lf 12544182333624451366932) (lf 62129722712165)) (node (node (lf 100616656707747) (lf 3482023) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 12765696389844702937114) (lf 62129856946225))) (node (node (node (lf 30238650343447) (lf 16980484285) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (lf 5839118407) (lf 7181459523)) (node (node (lf 2214830107) (lf 3522851) (lf 2214830107) (lf 2214830107)) (lf 12416491669) (lf 6376005711) (lf 62129454243881)) (node (node (lf 2885984291) (lf 3539285) (lf 2885984291) (lf 2885984291)) (lf 136901614182553) (lf 122610110881991) (lf 110016382146554406048989228)) (node (node (lf 22542605918217) (lf 3187075) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299262110) (lf 16980386005) (lf 132507057856689))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014928) (lf 548883) (lf 548883)) (node (lf 89464347826474012186542088) (lf 3441021) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356162593) (lf 16980287645)) (node (node (lf 10256632915856673923090) (lf 141304224686305) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7449600047) (lf 138551351017536) (lf 7449600047) (lf 7449600047)) (lf 56630687948871) (lf 15369789635)) (node (node (lf 4093878293) (lf 3211559) (lf 4093878293) (lf 4093878293)) (lf 103366039732372) (lf 7449731143) (lf 7584161893)) (node (node (lf 87650737709102135901454371) (lf 3490135) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638576050203) (lf 1108007568621101254) (lf 132507057873069))) (node (node (node (lf 1679517) (lf 16510632114) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 136349643374616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 123710025195735)) (node (node (lf 963870386419859607) (lf 3260675) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62126769446959) (lf 128657222615126) (lf 62126769446959) (lf 62126769446959)) (lf 7047012361) (lf 130307766132963)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (lf 101717107859607) (lf 7583965263) (lf 132506789388457)) (node (node (lf 1315106069726666786) (lf 3539297) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 35738222026781) (lf 6510288981) (lf 9298240007368015970476))) (node (node (node (lf 5570224147) (lf 136905775456473) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 1376296) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 12986944728738332016672)) (node (node (lf 119307280490633) (lf 3162383) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 13208364209916567371846)) (node (node (lf 8191210140627843104918) (lf 3408193) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339772715033) (lf 5704933395) (lf 131407546245291)) (node (node (lf 56627600613411) (lf 3178861) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 136904298930389) (lf 132507192058063))) (node (node (node (lf 10268876947) (lf 8255135803) (lf 10268876947) (lf 10268876947)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 17248821409)) (node (node (lf 102814874558611) (lf 3490073) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466515) (lf 138554572243056) (lf 1466515) (lf 1466515)) (lf 14027432139) (lf 8781695141208057757862)) (node (node (lf 123708011454623) (lf 3342667) (lf 123708011454623) (lf 123708011454623)) (lf 136901614297257) (lf 119311307415701) (lf 59930565189709)) (node (node (lf 100617059360931) (lf 3473779) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 122060489179290) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597587) (lf 9445818464106941382832) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238511067168) (lf 1135030266031079580)) (node (node (lf 100615582834835) (lf 141303956250817) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 15504007331)) (node (node (lf 12684861595) (lf 3424553) (lf 12684861595) (lf 12684861595)) (lf 30239992635415) (lf 14966989007) (lf 7047258153)) (node (node (lf 15235063971) (lf 3490139) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 1108007568553853078) (lf 139104127639757))) (node (node (node (lf 647199) (lf 16577781975) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 102265856147496) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595480224) (lf 123710025162911)) (node (node (lf 31337759301641) (lf 3482023) (lf 31337759301641) (lf 31337759301641)) (node (lf 62126769446953) (lf 1753174) (lf 62126769446953) (lf 62126769446953)) (lf 12101532535097922191368) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3408183) (lf 6375596055) (lf 6375596055)) (lf 105015642742935) (lf 62128917192781) (lf 1080992019110461608)) (node (node (lf 125905424130211) (lf 3424613) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311917) (lf 5973385241) (lf 62129856929895))) (node (node (node (lf 10403094675) (lf 141303956054201) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 117659958689846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1017924579749298371) (lf 17248821471)) (node (node (lf 7969822190145161576596) (lf 3293455) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080969475564880044) (lf 138553766936676) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 129206509461699) (lf 128108608643271)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023593) (lf 6107586627) (lf 129207851638955)) (node (node (lf 56628003266595) (lf 3285391) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472877) (lf 1117015867454570708) (lf 1080995317913796814))) (node (node (node (lf 10537345173) (lf 1711436586065690684) (lf 10537345173) (lf 10537345173)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 116561924366530) (lf 6913040483)) (node (node (lf 120409073901723) (lf 3440925) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 2064508) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 1908841)) (node (node (lf 123708011454617) (lf 3162451) (lf 123708011454617) (lf 123708011454617)) (lf 16711688377) (lf 47834326425623) (lf 68727060930661)) (node (node (lf 819750800968704162) (lf 3375481) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691405471) (lf 15101288605) (lf 141303419363565)))) (node (node (node (node (lf 145138219417609) (lf 1007667) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104447402121) (lf 105563317338136) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744829) (lf 53332690034767)) (node (node (lf 118209782161559) (lf 1157563659344150720) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (lf 126458200121538) (lf 1876069)) (node (node (lf 1319069) (lf 3260715) (lf 1319069) (lf 1319069)) (lf 11437260579666835947542) (lf 16040714443) (lf 8121032745)) (node (node (lf 12013887651) (lf 3318163) (lf 12013887651) (lf 12013887651)) (lf 102816351084699) (lf 66526426882133) (lf 132507057823917))) (node (node (node (lf 1695919) (lf 2039929) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 1008928926708973726)) (node (node (lf 84628054252200188107210760) (lf 3178761) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97318524526761) (lf 1785946) (lf 97318524526761) (lf 97318524526761)) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925142) (lf 132506252353743) (lf 1925227)) (node (node (lf 11611218085) (lf 3359079) (lf 11611218085) (lf 11611218085)) (lf 12953559227) (lf 66526963769369) (lf 62129856897071))) (node (node (node (lf 12013756563) (lf 1153058410315055288) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 128655075131446) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 141302345490641)) (node (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 131407277777063)) (node (node (lf 53330676293661) (lf 3375433) (lf 53330676293661) (lf 53330676293661)) (lf 12953526455) (lf 46734814781461) (lf 1062978719843958954)) (node (node (lf 10847144907794660253730) (lf 3408241) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298023808194401632412) (lf 1794139) (lf 1076488969238724782))) (node (node (node (lf 1237015) (lf 17249050861) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 7181492323)) (node (node (lf 981886983952629915) (lf 3359011) (lf 981886983952629915) (lf 981886983952629915)) (lf 12013838485) (lf 15906480325) (lf 57731273498665)) (node (node (lf 1008911880453062808) (lf 3424597) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115288604825) (lf 12617996333166656897046) (lf 68727060930605)) (node (node (lf 1035927981531652258) (lf 3473785) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 105015911309471) (lf 16980336845) (lf 132507192074417)))) (node (node (node (node (lf 630813) (lf 1666398938913718322) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 123155503644696) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744801) (lf 52232909938767)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4765294601) (lf 13134568226422340206628)) (node (node (lf 1302559) (lf 3440943) (lf 1302559) (lf 1302559)) (lf 101717107957927) (lf 8781650092566125297862) (lf 136905372803303)) (node (node (lf 24741763391523) (lf 3440993) (lf 24741763391523) (lf 24741763391523)) (lf 846779546229620890) (lf 53332287348761) (lf 139104127590573))) (node (node (node (lf 1812111379) (lf 1693419987324829752) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 53332689952801)) (node (node (lf 101715094462613) (lf 3244301) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 131956428636256) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 3277117) (lf 14966579355) (lf 14966579355)) (lf 1515577) (lf 131956429430988) (lf 109412288176133265261609034)) (node (node (lf 1026915284316102818) (lf 3506535) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12685107373) (lf 119311441764505) (lf 13503516619794991923246))) (node (node (node (lf 46731190542357) (lf 8389615707) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 1490998) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6778626117) (lf 17248821465)) (node (node (lf 10404224882845128286226) (lf 3375385) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11289668611578869858322) (lf 136355146301546) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 10625756967207516225564) (lf 3490121) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288719529) (lf 1531270608053633044) (lf 68727060930667)) (node (node (lf 127004935774371) (lf 3506545) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 12765696388194831515674) (lf 62129856716849))) (node (node (node (lf 47830836387863) (lf 140754468831420) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (lf 6912860231) (lf 7181459491)) (node (node (lf 1946378261) (lf 3178789) (lf 1946378261) (lf 1946378261)) (lf 12684927125) (lf 7449747535) (lf 8121032807)) (node (node (lf 3422855203) (lf 3359063) (lf 3422855203) (lf 3422855203)) (lf 9150449853405433495704) (lf 122610110881943) (lf 110016824881924623630434348)) (node (node (lf 26940786663433) (lf 3219847) (lf 26940786663433) (lf 26940786663433)) (lf 864796144030826654) (lf 15101239453) (lf 141303419347121))))) (node (node (node (node (node (lf 548899) (lf 9445818464107210014896) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582280) (lf 3473789) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35737953509409) (lf 1135030266031145164)) (node (node (lf 10256777031044749778962) (lf 141304224686273) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 91277957943850287122169894) (lf 1572928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12027736550504854511682) (lf 15369789603)) (node (node (lf 10478020867438799962132) (lf 3227943) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 103366442385556) (lf 7449862223) (lf 62129454227497)) (node (node (lf 11208532131) (lf 3539287) (lf 11208532131) (lf 11208532131)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 139104127639781))) (node (node (node (lf 1679533) (lf 16712130791) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 138548666662936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 123710025195727)) (node (node (lf 963870386419851410) (lf 3350935) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737416605737) (lf 131955757547606) (lf 35737416605737) (lf 35737416605737)) (lf 5973352517) (lf 128108474425541)) (node (node (lf 2080595991) (lf 3227955) (lf 2080595991) (lf 2080595991)) (lf 135802102669479) (lf 62128917192783) (lf 136904835899561)) (node (node (lf 1315106069726691365) (lf 3228003) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 68723839311931) (lf 66526963769429) (lf 9298226494919463764140))) (node (node (node (lf 3422773267) (lf 136905775456441) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 102266795671606) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 1585320401054597152)) (node (node (lf 119309428007061) (lf 3211535) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607913) (lf 128658162139236) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 13208364209916567371814)) (node (node (lf 1318945) (lf 3440961) (lf 1318945) (lf 1318945)) (lf 66524279136297) (lf 6107619411) (lf 130307900334251)) (node (node (lf 30239724216359) (lf 3195245) (lf 30239724216359) (lf 30239724216359)) (lf 12953559213) (lf 123709622493337) (lf 132507192058031))) (node (node (node (lf 117108257235091) (lf 2072701) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 123709622460577)) (node (node (lf 120407060603027) (lf 3522841) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550856883) (lf 1966192) (lf 12550856883) (lf 12550856883)) (lf 13758980293) (lf 9076843046387410583718)) (node (node (lf 106113677893785) (lf 3178833) (lf 106113677893785) (lf 106113677893785)) (lf 136901614297241) (lf 14295802005) (lf 59930565189677)) (node (node (lf 127005338427555) (lf 3506547) (lf 127005338427555) (lf 127005338427555)) (lf 11732412989545260630046) (lf 15101288661) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (lf 11806208974138999439392) (lf 1135030265628426396)) (node (node (lf 118207768879251) (lf 141303956119745) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 15772442819)) (node (node (lf 1286299) (lf 3457321) (lf 1286299) (lf 1286299)) (lf 34638307581975) (lf 16040730831) (lf 8121098345)) (node (node (lf 11476983971) (lf 3162463) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 1777753) (lf 139104127639725))) (node (node (node (lf 148439304618014) (lf 16577781943) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831894059) (lf 105564391079976) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 18143619751945) (lf 3514795) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 125358956118106) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 12101532535098593296392) (lf 130307766132901)) (node (node (lf 6375858207) (lf 3424567) (lf 6375858207) (lf 6375858207)) (lf 135802505322663) (lf 7584096337) (lf 1117020816129425576)) (node (node (lf 11611185315) (lf 3457381) (lf 11611185315) (lf 11611185315)) (lf 68723839311901) (lf 66526426865689) (lf 62129856929871))) (node (node (node (lf 12013707411) (lf 136904835801273) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 15101321377)) (node (node (lf 7969822186296669536392) (lf 3326223) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080969475564880040) (lf 1867876) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 129207314800843) (lf 128108608643239)) (node (node (lf 53330676293663) (lf 3178821) (lf 53330676293663) (lf 53330676293663)) (lf 66524816023577) (lf 6107586579) (lf 1071986469458690250)) (node (node (lf 56628540137507) (lf 3309935) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472861) (lf 1008925627905638552) (lf 1080995317913796782))) (node (node (node (lf 14295441557) (lf 208915598884924) (lf 14295441557) (lf 14295441557)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 125358017388738) (lf 7181475939)) (node (node (lf 120409073868947) (lf 3178785) (lf 120409073868947) (lf 120409073868947)) (lf 12550824083) (lf 1712333) (lf 62129454243941)) (node (node (lf 864779649745649816) (lf 3277139) (lf 864779649745649816) (lf 864779649745649816)) (lf 12416524441) (lf 52232641372183) (lf 62129722662989)) (node (node (lf 1035923583082487970) (lf 3408249) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691372719) (lf 14698586317) (lf 132507192107185)))) (node (node (node (node (lf 1245321) (lf 811091) (lf 1245321) (lf 1245321)) (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 53332690034719)) (node (node (lf 100615985488019) (lf 1157563658807279808) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 126458200178887) (lf 59930162520133)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (lf 11437233557518980268054) (lf 14966972615) (lf 132506789404901)) (node (node (lf 15235113123) (lf 3342687) (lf 15235113123) (lf 15235113123)) (lf 855787295844221098) (lf 48934106603545) (lf 139104396091597))) (node (node (node (lf 13825851550) (lf 206716307046488) (lf 13825851550) (lf 13825851550)) (node (lf 129204361732267) (lf 123156577386536) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 1008928926708908190)) (node (node (lf 84628054252200188107194376) (lf 3227913) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783085) (lf 125359358771296) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 1062977070778040484)) (node (node (lf 14966595743) (lf 3211577) (lf 14966595743) (lf 14966595743)) (lf 9076626847213796245654) (lf 132506252353741) (lf 61030211084387)) (node (node (lf 125905692598437) (lf 3408231) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 8120901657) (lf 61030076833871))) (node (node (node (lf 801725406134829203) (lf 1121531562716496056) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315267629) (lf 131953610063926) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 123710025113761)) (node (node (lf 50029859676187) (lf 3211543) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405331) (lf 138553901154406) (lf 3691405331) (lf 3691405331)) (lf 1053962173398221003) (lf 135805324288167)) (node (node (lf 53330676293657) (lf 3408201) (lf 53330676293657) (lf 53330676293657)) (lf 12416639145) (lf 1531272257522516036) (lf 1071985919098699946)) (node (node (lf 10847144912193109418018) (lf 3441009) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1564735) (lf 12765696389844703002698) (lf 1974385))) (node (node (node (lf 30238247673875) (lf 141304224653501) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719403) (lf 119859653066816) (lf 3288719403) (lf 3288719403)) (lf 5839052867) (lf 6913024067)) (node (node (lf 981886983818403986) (lf 3391779) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685090981) (lf 1941709) (lf 66528037642343)) (node (node (lf 1335331) (lf 3473749) (lf 1335331) (lf 1335331)) (lf 136902151184553) (lf 12617969311018801217558) (lf 68726792429645)) (node (node (lf 1384489) (lf 3506553) (lf 1384489) (lf 1384489)) (lf 864796144299327662) (lf 16980336797) (lf 141303419363505)))) (node (node (node (node (lf 630829) (lf 2023651) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 125354526933016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 52232909938719)) (node (node (lf 819742003801809042) (lf 3195139) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 5973352519) (lf 13134550210374361710628)) (node (node (lf 2214846491) (lf 3178801) (lf 2214846491) (lf 2214846491)) (lf 105015777091751) (lf 1712209) (lf 132506789404841)) (node (node (lf 55528088969251) (lf 3473761) (lf 55528088969251) (lf 55528088969251)) (lf 855786745484361882) (lf 8120901719) (lf 9298240007368016167116))) (node (node (node (lf 3422724115) (lf 1693419987324829752) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 1585320401457315920)) (node (node (lf 119307280507029) (lf 3260685) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607919) (lf 136354475212896) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 1892455)) (node (node (lf 12819095703) (lf 3277119) (lf 12819095703) (lf 12819095703)) (lf 35737953558569) (lf 5839167571) (lf 109412288176133265261609002)) (node (node (lf 1368103) (lf 3539303) (lf 1368103) (lf 1368103)) (lf 12685107357) (lf 136904298930391) (lf 132507192090855))) (node (node (node (lf 1243008891927830546) (lf 8389615675) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 6778691653) (lf 15101272225)) (node (node (lf 10404368998033204142098) (lf 3408153) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499315) (lf 138554169589866) (lf 1499315) (lf 1499315)) (lf 5436448837) (lf 135805189808295)) (node (node (lf 88521357631641) (lf 3539273) (lf 88521357631641) (lf 88521357631641)) (lf 106115288719513) (lf 1531272257522401300) (lf 62129722712141)) (node (node (lf 100617059377319) (lf 3359091) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211759) (lf 14967070923) (lf 13577312605488510992464))) (node (node (node (lf 47832447000599) (lf 141304224751857) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243499) (lf 128655746220096) (lf 4228243499) (lf 4228243499)) (lf 6912925767) (lf 106993846205060452603936802)) (node (node (lf 4093878299) (lf 3195173) (lf 4093878299) (lf 4093878299)) (lf 103366442500260) (lf 5302214727) (lf 66527500754985)) (node (node (lf 2886000675) (lf 3408215) (lf 2886000675) (lf 2886000675)) (lf 1531963) (lf 135804250415303) (lf 132507057873125)) (node (node (lf 31339370061861) (lf 3375485) (lf 31339370061861) (lf 31339370061861)) (lf 860289795624386718) (lf 16980385997) (lf 132507057660081))))) (node (node (node (node (node (lf 141841429446674) (lf 8892402629997261095088) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678565896) (lf 3506557) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568176) (lf 1008926177527169180)) (node (node (lf 10256777044239291965458) (lf 141304224555201) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 15772475619)) (node (node (lf 10805813403) (lf 3375401) (lf 10805813403) (lf 10805813403)) (lf 1499191) (lf 14027448523) (lf 8121032805)) (node (node (lf 11476967587) (lf 3359067) (lf 11476967587) (lf 11476967587)) (lf 94905178124558541550665754) (lf 1108007568621101206) (lf 130307900350669))) (node (node (node (lf 13691617436) (lf 16712130775) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034107016) (lf 1245208) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 123710025195679)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 136353804124246) (lf 62125695672361) (lf 62125695672361)) (lf 5436383241) (lf 128108474425509)) (node (node (lf 6375596059) (lf 3277107) (lf 6375596059) (lf 6375596059)) (lf 105015642841255) (lf 6510223437) (lf 136905372803241)) (node (node (lf 95119098552483) (lf 3375461) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 53332287332377) (lf 9298240007367613317292))) (node (node (node (lf 5570256915) (lf 141303956185305) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 105565330604086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 15101321433)) (node (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446912544936) (lf 131956697071716) (lf 864788446912544936) (lf 864788446912544936)) (lf 129207314784459) (lf 13208337187768711561254)) (node (node (lf 53328528793629) (lf 3506497) (lf 53328528793629) (lf 53328528793629)) (lf 66524279136281) (lf 5839151171) (lf 130307900137643)) (node (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (lf 12953559197) (lf 136903762026649) (lf 131407411994831))) (node (node (node (lf 10537312403) (lf 68727732019261) (lf 10537312403) (lf 10537312403)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 9445746397715736690848)) (node (node (lf 120409073885339) (lf 3162395) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388643) (lf 138555109113976) (lf 12282388643) (lf 12282388643)) (lf 1679563) (lf 9076870068535266164902)) (node (node (lf 123705863938201) (lf 3211601) (lf 123705863938201) (lf 123705863938201)) (lf 12953526441) (lf 118761551593620) (lf 68726792478797)) (node (node (lf 127005875298467) (lf 3539315) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405495) (lf 15101288653) (lf 13577312604388730732592)))) (node (node (node (node (lf 13020446866) (lf 1007715) (lf 13020446866) (lf 13020446866)) (node (lf 128104984289447) (lf 100065759117336) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 1826911)) (node (node (lf 100615985504407) (lf 141303419248833) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 117661570228418) (lf 15772442787)) (node (node (lf 10805813397) (lf 3506473) (lf 10805813397) (lf 10805813397)) (lf 93694038668630720082395158) (lf 13893198023) (lf 66528037642281)) (node (node (lf 12013854883) (lf 3244383) (lf 12013854883) (lf 12013854883)) (lf 105015911276699) (lf 53332287348821) (lf 139104396091621))) (node (node (node (lf 1433759) (lf 16577650871) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 116559507521576) (lf 58827831861283) (lf 58827831861283)) (lf 9445602263833815416992) (lf 122610245099679)) (node (node (lf 84628054252200188107210772) (lf 3547567) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11216124826914795126824) (lf 128657491050586) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 12101532535098593280008) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (lf 7010591510958326464662) (lf 12396716473473078771788) (lf 1117024664621465768)) (node (node (lf 125905692565667) (lf 3506533) (lf 125905692565667) (lf 125905692565667)) (lf 11658630518499585654812) (lf 8120967257) (lf 62129856929839))) (node (node (node (lf 10403111059) (lf 1153058410315186392) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 125356540198966) (lf 3288703019) (lf 3288703019)) (lf 5704818755) (lf 123710025179345)) (node (node (lf 7969822190145161576584) (lf 3178773) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (lf 129207314768067) (lf 135805726957799)) (node (node (lf 35736342732825) (lf 3227973) (lf 35736342732825) (lf 35736342732825)) (lf 66524279021593) (lf 102157552558725185994768402) (lf 1071986469458690218)) (node (node (lf 56628540203047) (lf 3342703) (lf 56628540203047) (lf 56628540203047)) (lf 16980091053) (lf 1117015867454570648) (lf 1080995317913600174))) (node (node (node (lf 14295474325) (lf 1711436586065690684) (lf 14295474325) (lf 14295474325)) (node (lf 15906349229) (lf 1523770) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839618) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 3211553) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606373) (lf 15906513101) (lf 66527500755045)) (node (node (lf 1008894837821505688) (lf 3375445) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 16711622825) (lf 12617996333166656897094) (lf 62129722662957)) (node (node (lf 1035927981128999074) (lf 3424633) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 106115691372703) (lf 16980336853) (lf 141303419363561)))) (node (node (node (node (lf 1376393) (lf 811059) (lf 1376393) (lf 1376393)) (node (lf 97318121808009) (lf 117657945423896) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744825) (lf 53332690001999)) (node (node (lf 118208171532435) (lf 1157561459784024256) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 5436399685) (lf 59930162274341)) (node (node (lf 1286293) (lf 3457325) (lf 1286293) (lf 1286293)) (lf 11437260579666835849238) (lf 16040714439) (lf 136904835916005)) (node (node (lf 8338730055520019054755) (lf 3375457) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844221082) (lf 6510288983) (lf 139104396091565))) (node (node (node (lf 1204243) (lf 206716307046456) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 1008928926440472734)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 126458870415456) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 1044961022799544484)) (node (node (lf 10671579287) (lf 3359035) (lf 10671579287) (lf 10671579287)) (lf 9076653869361651826838) (lf 123159329751244) (lf 61030211084363)) (node (node (lf 15369314469) (lf 3424615) (lf 15369314469) (lf 15369314469)) (lf 106115557187741) (lf 123709622509781) (lf 61030076833839))) (node (node (node (lf 1220629) (lf 1153058409375531192) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 136351656640566) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 141302345490593)) (node (node (lf 50031738724379) (lf 3227927) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 1884262) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 128108608413863)) (node (node (lf 10625612834976808796184) (lf 3424585) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12416639129) (lf 1531272257522515988) (lf 1941613)) (node (node (lf 96218610196643) (lf 3457393) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 12765696389844703002650) (lf 62129856946257))) (node (node (node (lf 47830433718291) (lf 17249050813) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 123158187999296) (lf 3288719399) (lf 3288719399)) (lf 6912794691) (lf 6913024035)) (node (node (lf 1286173) (lf 3457315) (lf 1286173) (lf 1286173)) (lf 12685090965) (lf 5436465223) (lf 7584161895)) (node (node (lf 2617548835) (lf 3490133) (lf 2617548835) (lf 2617548835)) (lf 136902151184537) (lf 12617996333166656798742) (lf 68726792429613)) (node (node (lf 26940786663461) (lf 3539321) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299327646) (lf 15101239501) (lf 141303419347177)))) (node (node (node (node (lf 147339658756124) (lf 2023603) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123428) (lf 128653061865496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 12913153249393756454942)) (node (node (lf 963857191877664914) (lf 3219847) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737416622121) (lf 125358687682646) (lf 35737416622121) (lf 35737416622121)) (lf 5436399625) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (lf 105015777091735) (lf 53331750412365) (lf 136904835915945)) (node (node (lf 55528357437477) (lf 3490145) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 5973401625) (lf 9298240007368016167084))) (node (node (node (lf 1812127763) (lf 141303956300009) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 1585320401457315872)) (node (node (lf 101715631349911) (lf 3293453) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751766697) (lf 138553498501216) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 14966579351) (lf 3350935) (lf 14966579351) (lf 14966579351)) (lf 35737953558553) (lf 6107603027) (lf 109412288176132714901618730)) (node (node (lf 25841275035683) (lf 3391851) (lf 25841275035683) (lf 25841275035683)) (lf 16980091067) (lf 123709622509721) (lf 132507192090831))) (node (node (node (lf 1243039678521843730) (lf 8255266907) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 17248821457)) (node (node (lf 102815008792731) (lf 3424537) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 1917034) (lf 1532083) (lf 1532083)) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 123705863954589) (lf 3162443) (lf 123705863954589) (lf 123705863954589)) (lf 136902151184567) (lf 14564368581) (lf 62129722712109)) (node (node (lf 127005338443943) (lf 3391859) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211743) (lf 14967070875) (lf 13577312605488510992432))) (node (node (node (lf 47832446984211) (lf 141304224751841) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (lf 56630151012419) (lf 15504023779)) (node (node (lf 2214830101) (lf 3227941) (lf 2214830101) (lf 2214830101)) (lf 103366442500244) (lf 6375989323) (lf 7047274537)) (node (node (lf 3422871587) (lf 3424599) (lf 3422871587) (lf 3422871587)) (lf 34638710399003) (lf 122609976533143) (lf 139104396091627)) (node (node (lf 26940786647049) (lf 3391869) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 16980385949) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f43634cc586a610ba661c45b0d3133062a3889883f307e40584cbf80fa0f5c1894cbd83921b1a58ecb1d06251d8e336876308be1a6265dc71b10fa2142494c9291416236a65cc8590ec221aa65bc66d0eb21c0434c4903800e240c44ec9fb113932d60a988c5918a00b2659c60f0c7d1cfe03e857489b7095c128840c89731cfc39e84db097132c64d988b113d620d2657c53f0aa922de45b801e961b2c344f74cad8e0e2e8622e869891372e8434c489991362262655c47d0add32a64fa89770aad329e50188a9915227bc41c4ca590d2229e45389fe99471a64650cb0d1355327e22e8c9d8d32326e4d6855492bf27e44af4c99888213942374323830a0c8c1804c97910a325430083cc992b21ec649c60317e1303629a8c0c9923014404e4c8f86b62ea60f08224879b0f345d44c8d89de13ac35941e58f8a07943704c8b86b60cc2644c5fd179a21ec2ff8ba8989b12346264c8789ea009c2ff87a4990b13c42354c839056122c63f86df0b161f143e18c81813600d263fc00d091631f636f8c7b8dca1f140f54c79956a16f454f4c7789e211ba630cc6118eb1c443818a3698e71f144054c718e162b32630cc61158d31be6338c6d8f362cc2635c67f0d6d31a663387971661319e43d83cb1661319600880b498c72aac2dc8a9898c31c2c51e4c5f8de21c2c51c4b318bea2cc262ec3c905fd316e2dd858896b71f145ad4c5982262fc262bcb4d10693156146880298a709b40134c51857e089a453c8a713da20d2627c1d9066925664ec8958989b1f0c36f4c4b8eae1aca624c83d188f2e744f64c4584d6009a621c669037a1b82620c37110a530fe1b88850987b2e742ae4c3b837a0cd261cc8b112f615ba61bcc35120d25fe4f8897e986b282c4bd4c338556081a618cb73134d24f646489cb127930be0db87230d6930b633986f5185711f43614c298d02208a613c1b70e461a043be86b497630d9c5d8498d93f22632612c2df07660bf2611c367058a1092466c995114b00b445288cc984314b43214c1f8a8a18442eb4c1d81da178a5ffcbff0ab925c64b88a011331306e5fe8956983310fc2484c1786b2215260ac0ed0739304e3c880269823080c488c8af1221242e4f8890a981f2e845b74c0d8f2220325f8c79517e1302e5858972981319ac3614c078cd61b1a5ebc3e717ad30160f086e09807145c4054c01852a00d25ffc9730c8a2ff6454899a97f71c6c4274bf986b2214a5fbc36b10a52fd6311858697e725544d4ca0113512fc63cb802697df2c6c4834bed93ea238e4d088e297d7209c5b24be996e6265a4a0c929141625025f3cb0317cb22a44f748e793f2239a5f1c9ef13e225125f0c14107f52f7e3b586ed16d92f761e4835308512f6e162842c97b30efc1cb4bd785ca0cca5eac9f313721b125e9c469004d2f4641482dd06b20cca486c3a510d922ae455890c979f18b426685e2979b1e6c0134bcb8e3e2f261ba8850978f122c2c54bc590da2f0e4f68bc1940227fa5dfc8a713fe21b25dec8270b7a22344274bbb8b7221525dcc36b10a12ede45389b4976b0b741a9833296fb2df41014bb38c5e162a5d8c2c5085d2ebe26785e2975b0dd41628224975725c445389ed10712ea61e58026974f0b741aa833492ef22b44bb4ba59102214a5d1c87f10a52e862ac89ad935a27644ba4b9f92aa2e76500897097370dbc42a4b998d862e5e5b989ea972b27bc4f889d4972711ec3614b9192b227644f9490593d224125c7c881171b0d7c4284937916224da5becb7d1219243e4ad890e97171c5c427495b915a256a5c4c78510f52e1e241856f0a0a1b0a5c2c36b111621425c1c02d090a254646389e912a12e06339881a96ff151430d84830add2df64558b7b93e620ea5bcc2dd10520d6419a4b779112213a5bac4830ce61ed4361491391d2272c4894b73941626ca5b8c4f1004d2dbe22e869c96db19ac34d4b6b86062da61e38b67878a009a5b2c5b90b0d2d8e35b86b509e61e4c0134b618d6e1ad4279846a96ab145c5aa4b5f84861d525aec1db0e3e1b925adc7c300692d663de875496af20944114b55853200d25a9c9b31416241a5a8c23307312d3e3428822969b26a450089ec9697020403f8b4496930c443628b47925e26e64ec89b8968b07340e78b119622001a5a1c0570aad2d060cc86b8967f0fac1cb4b3d915626b259dc07d06252ce60e4831096672ccc4bd4b378d0e208a59ac8a712e2155a599c8b112dd2cc62f9802687870f0c1e08026965f0bac596c2ed001d2cae3a7875504de2ca62748026964f0a540cb48c5918a22e600f889f913e22e2592c7ab0d89226644c800696471a3426787529643001c00f889913f222da4b2c00712ca27e444c4b1f86222c764f58b1b941624a258cc7010d352c5e3c6878b004d2c5616f83b3072d2c4e264844a962300b444e89fb11892c3e462802c961b21a4585c8a914052c264ee8a0b13d52c1e22184410e992c16049858896071bd441b4b0183c21b9257fc701106d2bf6036856695f70d0441c4af58dea20d2577caef15ea06dc57cca4715ef0d2c5144af595de0d141a081b714592bce2ce85af15392bc62ce8a4a95df0cec17e4ad395de2b2456986ed15c12bbe5778ac30dea2b1a577c6ef0e022b42576caed15de2a1c2cc8a8a95df16942c98a9c95db2a54553858f1579) (q (ReplayFast.packedGroup 6 0x153e4b6854e91eb25ac2a742db924e0b6a479c92505b50a1648d828484b7246412d48eb922e096a0c1c8f70305232e47a8182919323e40c148c191e6060a082c8eb020900b6465802c917b2324016401f9182007a45dc8bb003d228e45e801e800f228c00348a19142001a5afc68f16bd37462ce8dd09b131dac6c44d398d1234e2618c66b1861327e3788c9e9aef1bdc6bb4c69910a31a26ddc66b1b7538863408e2086470b9c1914c2d8f5630b25e4c725179135361738d4c9c5f20b47174dd5905a37525ecc2df17b135f64168d7c83cb1a2c0f24bcb904a2f2a5acc68716b12d763458b5c87eb209c1fa4dfd910237f271bc36b184937ae1b38dea9b4313946d04e358e4a2152719c5a112f538c612e82ca9c5f0b946ea4e2d899a1d4a5c0c48d0dd1277e50089df170138ae3bf887a8a1b2014286880c9c53133434387c70e9927fe4ff88389c4f06f423986e49c4b06d40134c4d90563132711c82b104526fe50089be9c431e1c3a684e50d6527fe4ff89ec9c3f04ec1cb4e1d8a8a2a1a62ccc5910f5386e3c08783004d386611d83949187230c0164e1789821d3270ac263048d384e27886b89a3f11f468f4e11884a05143224e0f895a12bc21984609c1b0a0c14083109c17061c1ca48bf803e264c45f4e098a8a15ba703c8150d3103a6074800e9c0b2164701c75b10d513be40284ef1015275e4eb89d9133924f649e802c913b22740034e01855a227e00f889f123d253e4f4894e9bff09041ca4dfd877221ea6fdc18f031a0e526fcc85b10d127fe50089ff10d537de12f83949beb0a3c1ce4df3839a19dc3624df184860e526f7c82710a937b63ad8a909bd706dc6124de9825e041c0b74ddd9bba1b0a6f3c72510a127463ee89b393a226ca6f2c42d084e04440b74de3890e160a6f0c4cb0895377e2a28a889bbb20542ba4ddb8fbe21ac6eccbc113a5304e1ce839502162caa3cfc79318251e763ce80250f3d375e156802d118624726eac1e10661374e3828ce69a9b079c19c4b65804600843d043f79a9a37321fac13d02822d9219bc3f7005e0fd2197c337103e0cba602c82d1809374637d847d106a33ac2bb4dcf9406266c43681010c7d373603e859f0ae9372e24785090a2e201a6e4c3f316a9371e3018601004d37162fe85ff004d370e27b856e883f107c20983309b8305041fc4dbf8a5a1eac37b875b0fb936f62c78ce29b771bbc41b8b970d8d36e618082fd022a01c26dbca69074a29f26dac4ef0a6d327e3358c9e9b670cf46d8c2d107ae0c426d7c72719b9327629f85a3193936b64ef881a9b5706ac35a4b4983922d226d4c5a30a7e33926d3c7210d75369609e858a9b4719ac3368ace918727e44614da18882134a618c6c318621a6267ac81b19ea15ba6cec4731b39367e01680831192272c46c49ad8aaa26b434e4d9d80e615d26cdcd690add3666376845d09522e7c2aa4d9790b21d844344d9585561f9a6c9c6ed0d3136463b5845d1b1f21a4605855492e727c44b94d8d901e21a26c5c2e510453626381886916161a6a4d5c9f11355237e4f888de9b0f222c5fd4d8591162fda6c1c74b0bc536062568a0312af27c44ab4d7f80d20bfa499c94b126535f633f8d789af720ac005848b013a162a6bcc2dd104535de335876b174135d622e855c9ae70dcc2124d71936a1dac6b1ca011ac535be1ea840a9adb11f46b5c56f0d8635a64dc898097f720945fd4d038b2e340a6b3c1db0dc135962da883c9ac727fc4344d6188e615ba6afc9d913ad35762cb847d1ab714b42544d598e1a16a46abc8351aab311c2aa4d5385c6208a6a8c67f036e1c6435b4d4f93da20ea6a6ccf90625352e58d896e861b0c343644d4986262d2c18848c7918e00b26a3c47d0ae92e665cc88349a8b1c344538d3e9a871c543594d418f5220224f7c1550c7e27bc41e499f9342267a69fc8590eb621a2669c00b01da334a69ecbc310e134ee2678b230726178a69cc4670d661b442254d378a8a25ea69ac15512f634ce697863e921b21744864d31902221b2697cc35132d34b657f876b161932f63358cbc93a3282c4e84d2b85be0e5a694c06d01a1349e586883697cf2f9c5014d2597822662691c365019d34863d58d1f8ce61b0a686c5af0e1a343468ec52d0b5e18f268dc2e50729337e2398cde915b22b44cf4d1980d20c0a5fec5b317f9345e036837a9a2b17046204d138b4a20d2688c7570d31343e2aa8b7312dd25464a8802c9a1b27bc41a4d0b8b4e34260aa863e9a0f07243624d058b46340e296863c976f072440d86c5176e277a496c9f1125926de4f889b697572eac2ab4d0181260d740674cff8d0e1d3267ec5ad069a20e2456cccb115a276a67dc473187133e64c189a1126133de004800b0d2133d64be8a0113bd2cce29e847d08ba15bc599855497fb0d340aa88390c7e27be5fe89ee99e70e7c4364cf185560812677c34f19d133b64148bf899d730d44f54ce98e2620ea4bdc07d0ae522c603e88b112f615ca673c2ab0fbd339622e855499c714f42aa4ce18316208a66fc7a90d85315e3838c5716dd33761b7885099b714f42ab4cd998ae1a6a66bcb4d0d352c2640d8b09107533560f386e899a7134c2f149498d22208a457c8af12913346168831296172c2c4d54ccf86b20b7417e4ccd8a5a1f72665c52d0fcd33263778834998f) (ReplayFast.packedGroup 6 0xf2c6e24f858d8620542b74f83904a1c6c42a44858b6212127c0cf771efa22dc7bfc77110d13df61d4886c83c70b9c0f1446188c2253c45d4f7b854e1f9a7bcc99b1b9e3abc45b4f77874e1dcc4354f758c7a349443448fd91fa1c4c0088e6d00ea12ac0d1845111393dce13d828104093dc6102820304a20ac27b7c34902aa102a77ec3ef1df93db633b81c30d893dae22084e508d93da622e8a989ecf3bcc4114f6588b215527b1c8b511753d867a584a89ebf18f409186449ebb1a047098f5c9dc706647714f5d8d021ae435a87ef160e11aa7a6c4751e993d6e5748f539ea62b927acc6b91eaf1a0c342800e9eab17bc5594f539a1a2b02797cf2f02b1358629e8d609ea32f044954f4f8b1a21527a6c5470add3d2e61a89529e931ddc45b4f478a7a15ba691c0930b82348a7a2c47308953d0e3be86b29e6f14b479b4f418e2a19fc3c786b48a5314a43ae87dc9e7f0b9c79ec68f10453cee11483849e73035c2eb4f378e223b5279ac01109553cce09d80549e63055c797c8bd11e13cb60f486e883c7078c1984485802212b424284ae9e5711cc2564f298f0a1ae2793c01309593c963bb89a4963f1bf40e48b1f106d3c8e27185369e430e940aa84089e3f024c417833281bb049401f80dc9e3b04b430b8b0e9e3719ac379869c9e3316bc41c4f17940e267c31f4f158e422e3274dc35f1d353aee4178eba9e27152401f85729e2323a406e454f800200142a74f0f91ce22da75cc8290b823ae2786c9b911ed3c2e281856e9e1320943744f0780b602d2636cc6d10f53c162a0854311393c0e34086b49e0319fc751848b16c1114e46188c71142114c45b4eff831a091277ec3ed00693bee23586b89df317d458b8c669def14f45554ef5950a0f5c52d4ef385ce0ba40074ef18c5a00d2777c48d00693bb622e870b0aaa20545b74eeb84f60a041004439887225aa774c8c3116e117c2ae44538a82114c2aa4ee7905e3ae2772c5550cd23b8e22686b89dc3169441c4edf88ba1a82489c0dd122608c2764c377104e3b2276ec68f04721d3a76dc53d0ae53b6600882049da719fc3be8ed29daf1a043c486b89dab00442574ed38e2a1ad2768c76d0a561f72767c5ef15313b3658b887a9d971ef436f4ec98b82214a2a9c8150aa61a72763c2e910453b162a0854311313af62968ebc9d8715344504ec18ef6007c4e3448588661212582c82f16093afe2dc8827109d3af62d8863c9d7716ec75cc0930b0d3ade33c8eb58a9625aa759c1c703862c42758c1530c7d25360a588c312993abe293863c9d5b04fc31a41d5840e08140bb81d492e325c42aa4c39987227aa755c44d033231aa67ac47d19e93aa64cd863e9d4f14844624ea586ee215a5c6c82917193a8e33f8717104a1b7a750c2ab19953a7e233844a9d3b19fc3594e9b9052214a74cc2a10fc93a564148e9491d7067c1d082a5045623aa74bc8290b8e3a561b288529d2703645904083913a23540414e8f8b8e3a3a748c6030c022c5c1e6887a938b0aac4e24e8f86ee214a475c76511d53a364318ab29d17235c4634e89837a0812743c1571d0b228c4784e8388be1552740c5450ae539fe5608aab0c222aca73ec2d1062139ee11a87509cf30f5c1d284069cef090c6094e7580de0f1c17f4e739ce628a41a78a0e9ce70d1c1a28a0c9ce3294c3b08a4e9cdf16bc51a4e6d869e00441034e6b959a1c245214e69826a05ba733c293052e065a732c2431c361d3a731ce1b0e99398601985111cbf1d544ec82449cbb1454288844a9cb704fc0514e539ca6396656f87611599395e56f8ae515ae39563d5873a9ca72b7c7278acc9ca3368c3b086989c9f19b434c4c8999122b643b08ac69c9b14b400884ac997b2b345218ad7197a296a725c6310a3218d4017813f0fa21b442c44e498a321f44723c02f0c6d3916347863385c2208a318c633006218c2721c7ef0fee1d32720c85d14dd38fe34688229c7b04fc04f4a0b941616bc2da8a1a94172af42d88a2293f7282c4fd4e3b827e029271cc6890dbd38c6170882303160bf26d6c2ff060a0b840dd4d4d9a9a28a419f8a0c9a9b0d2419e8a0e99131d6c3b58ac49417282c54e85a11435320e08b856693cf17b44f34c7f81320cca531c85b10ba298a5aec2c904d22cce12e874e941716642d98a169403110423189f093cb002417189e493f72af4553859b144527e64b586c70ad715ac18a49f18e9a27643d349e98e1e20da4f3c5dd0be2276401349e580d2278e18082ff04d606ea4f0c3d7067a101a4eec4cf089527663a682630ea9272e0aa83490819271616883d7067a07241888941080d26960cf8b6c8c8319044eb87e693431a246414993910e32224c5c68918fd26262c88b32930f20b46a64983904a2d7249fc2871c61007e49f801e920324fc480402d932600b245ec9cb1179228e4e588a2800f272c003467d93d219f2479c9e911e522864f488a091ff27a447f48d793d2235a468c9e911a122d64f488b492db27ec4e248fd93f623f247ac9f911e9245e4f8891692d728046d648cb9402232a4a5ca01131124e6500893891f3282c47c48c194162302493ca0b130d23264a588c891cb252c47249259342262a48dc9a1130523ae4ec88ea830727640c1481b93ce206a48cc9e51035245e4f0881a91f3277440d48f793c6206a33ec9a50cf9))) (q (ReplayFast.packedGroup 6 0x1a6289cc5a31943117464f86991022328289bca0510d144d6221846ca2671bdc6b65131935225f26fdcdfb03d544be028882285b7001c16d512d81a2033c02480a48dcf2074373512b905a208a894c78708ca1d3428b844aa24f0f9c8928109162944961a982fea2470e945225121858a2012876c71921d9447e414872706c6214288ec3bf05be0e522b5c8190ad5339640885a919c9446e19a908d0665446608b8c85222f002c038510f84861d4a08ac30105fa0454887511585be0bf4889c3bb077a009a888c2e10d0a0c0417e86b50d6e0454279910f84de009a886c70d15a1442e45289ce964f1a3c3a0826d164e304a884c71f1735441e40f8397073a046413080269f0b2dcc61a8f84a20b0a641fe80310f9d35b62cf8d6c97431d645d051038d0a1ae2761c4f50232009a2a5c54b1d85440616f8ff4a1ff17fc6e28bf1078221ea87ec8e901b543ee38e90f983be1b82661c775198543de757863d0c7e148408088c4a047209c81150f5827e0272879c2e121e30b8c00750ef85c61a1c40f82e1001e0b7416f8e5f09d2110422286df0dd207ac6a890ed8e3a1e9a83fc5a920fd43ae84282d3114143a600f89c70ef12bfe57f8b4d196d439e09e809ea1cb0aa446250e3823204341cc4bcd979a27ca870d0451069437e4408e90a1bb099c16550db869a055483150d9821603ba86bc24b04e1435612f8244a1a7044c0b750d1821a03c27dbc4f91f6d433e17f830306de06ea866c82b0dd1432e34387bd0dc543262ba85010ae5430e5b689a521853bae0e38eeb0d89431e03d8573024602ba1e5c887079543160cf90c3833a2c82860c35b065d42fe03e80ae988f311c2ac50bd81360cca85dc72710ad3e9e4468fa6a1731a1c3e4902aa107004476a9083095542de15289caa16b1c2441e50b3826e027a858c701107942be38e8c04a15b11f4855c5450c2215ba49ec62f0b0d0f9649e83e4a15301ec30e8edaa14f0a940cf82009e6b1bcc23e845d1e694276008909ca14b0a2421650a3885210943ff8890a1430fbc04f4c3b80e630ea84fc533100522ce4088d56802722cc009509d88ee12aa84dc5450c2215ca84cc88110a13ece38f8fb2a12f19dc45050958a321d32849c28b059542461ae809317ad423e04985bf17e9423614a81eca1170a5c0f650899782250a843c27f04ee101a794c6811e51421616a854312d524864828920a10713dc2975081889e2c8283fc45d195a20542ac507d877e0c0a83dc85913bd41e62ca897aa0ef216c436507590fa2fea839c88917f541c6155906f8a5a1f92836c251080d41ae120839c9ec73d8c009506984821d52833c29907f54196123839aa0c720e4830cbe30811417e09880a4a0bb1c7c42a505b88ae228282cc5ab1ae93f7e0e48fde932f0c5458d8996a0af07ac37450558076036a829c83920a333ac2ba493b914624ea827c59310713eb62e48fac881f0c042078302a09b24cc18a504b810215ca1d7c8a312760eba824c5af1a89411e41b904591f227aa5eac1c9068a2f544f4504387660e525dbc7ab0ce62eda820c53f0aad40fe2c98cdaa07b102c0808406a07740dc204903981fe336a81bc10319b540d640f902ca0670a8c70687dea0631844681502f83ba0fb4197502d8b7e161a815c2410e9d40a65e088690d2b2e744b586950aa9409e0a8864499af335c41b5025827a031a811c5bd17ef22345fb50219d8a23ec0d0501f92b6251a6a0c66b039239f4495892f135222ac4ac89b90d32081425786c50eae0a7428e8d40a03b02440b8501b8cde19c444c50198446089c14482caa02f072410049e18556278280ac9192027246c6e6501188fa3482807c0d1019a04c40b8500d8a7a32ac6978d04a0171dfc3a650099a06266c4cc897f178215bc803c81110d1401622f84571641400e47c89fca0031f1c72f4fff826a05c27fec777075621c27fdc7890f0e009a7fcc1c90cea0c5403f88a09fef0dc47fac06d05fd3fce01180210f493fc62ba8d690d8d100e0e4807d08fa1bfc0088dcd1302261445588e5126608140598403062d3fbe23e859f002237347a584ac9fdb12042418b109fd70f3c1e8802696e321ec1e783d116e13fa643d86b5023231127f3c3c11b8d3f96499881a9fc717c4559406180c2003a7f0c545122d3f7e4da86c49fbb0e5c130839c9fb70e944e24fd98fba2e5441b4fd79a560e6c1488e149fab06dc35a4fd385561c3c3f2404d904601347e8c2eb001d3f3e4d489d29f9b0eb40a7840c9f97117429f8f879f0e1a627e4c1b71f8f1e243c382fd060204540134fc589ce009a765c6871d953f0e1ac83309f830da46124fbf826e02727dec6891f771a2c0074fb98a023ede0968b0e9f6b0c4c13f831488eb151c23a85749f6707841b182229e2b222c78a4fb18ace04645e94b679cea2d9a592c6731649397e4108e5e9f5f1c2441b4fad82d603427d5c7bd0dc130662c4851518313ea62da859f154d3e9e2e18e9a9f4b11a46a14fa38a7e175a7d0c2c310113e7e2c98eda9f3b167441a4f9b8b2614f42b98ceb10713e6647289849f2f223474d4f9593fa249c2ea4f9392ee24627c8c5671f1f17dc7c6c43f08d92e2e4128b8a9f171114287848e932717fc4c943cb8bfe0f2a7c4c62b0c5200d27c3cb3d11ed2f366af87dc8f331e645e64d0182d616fc68043cb9d9a) (q (ReplayFast.packedGroup 6 0x4a7e94f8a370dfa2b0a94fc6ef0e1228e294ec259075d43461cd839502724342822c53d208a413a94dc5410a862d1294cc395072e08ec0738026a52f19ac3778698a52b1dfc3a8529394062f9457d8a5aa52317c42f68026a51f16ec2b3528d8352003a945c59310694a262ce8d46a50f4114581528586ae49a60369268a28f19b48a35283802a0872940c689001d49fe7f5887b24fb09b4181527b8ec2328293cc1b71faa1adc93bc4f3022949d62d49154a4e715fc72d527196e62c6c91e8817062949be1a0926c8a73199c2768538a4db415441b526b9a422d1c18952699fea0c045b3926784d6499608c83d2a4c709bc1368304a4c342248b0525f962e1d3a89cc82d066a1b9489c86e0a4bb37643ee525b821a47ca92cc58724af012404e4e1f8282387a4a6ce0f129a190a290c47b0a4212b292ac81f10421b9471c9253852e07aa928c5f7249f17ec01350eb902643aa926c2e900122de41ac804913c549262cb8caaa4832bac42d8ab299af49343ab87850efe21e458b878d021a045c92482df24820e6c181833b048606648678acd15d22b94407870119ad49269248a6ea49b492443d83bf14dd492e3a9874d05260912924d2431d19491e3a687510d1e49161488244a48717cc2fa8feb1d9949061df8ecd247f045c17f4ef991023be282ec82520b948f60e486ff0d8d42ee1ba888b21753cce410813f1e6548ee287844509a148e600684cb048d48de26392358bd6009a919c099067148c60d58e66a45f123c916c00b013d47ce09b91f2a4571c5437052298b521c1c22e84a8a44f039c1cd522584761d3a911c299028200d2910c88f2241487e0e481cd034148761548406a43705ac333505593da2f0448641278bb617540939054a43319b45845217812e003a90ac13d00a9484e3ab851d100548462838f22a41f14f42c88d90a41b2014905c25d058d322e0ee8c8aa41316f42c14c3188ba30c2903c1e90dc12c9e26784c701ce03b40138b27001d48163128034a4071174900c47d18631bc461851ff8a7a164464f51fd89ce134a8fdc58f0c2218f28fcc5e3021a03ba8fbc0210c1947d6535876b14c947ce02780eea3e30cfc1eb8f209ab71c0c22e85a31ab547be3358d92a3db186475951eb9932178c08684f10c1947a60ee83309ec3163c29e86ed08fa11742968f611955479e3ab874d1911466e1458224a27304f45aa4f81852e00d2780c09b0b0d32863788ca0976f1be45db4e5190ba3e0263fc6f12271100e2cf8402897b1a3425e49ef8e2e3c023e6c7331ca11f2e2d989ee8dcf0ba463f46e38dce1b8a304c7cb00661f32302c60500461822875c81721d532863358ca0a2771c0c89d4d8f90b2363a894c70323352f5637e8bd488070cf42014f5d8efa3d7225ec4bd225130b637d8c2c98af16a462b4f358b2a3cd2500c443140127be1a689eea15316548544f7d90ba3df27d2c7911f493dde42e8f769e73218c79c49a58de6269275bc85f1d6d398628c8e609cdb1c4c736498b9056262a792c6f31e49479637b9010974319b45d050fb8f8a43ea63fc82f18fd443e347910ea11f20bc847502f86b640ba74fc6831d3d3bfe1478efea2ff143c8bf50d5830e43527dfc04f1f7d42ce02790b29a63169441e89ed173a2f046988554a3c723944bc51e185a20c528efc39f23bb015c17f51db801206c46dc51d980ae15728ebc2eb104532d60a68cb4a3ab2e5441e51d380220d2410351d1830a1b928e7c52d0dee1eac4e89010a39b0b74417809306ae0cd28e5c7ab0fb9472616e8db9229e002488d51c78b5e45528e2c00b01dd22a62d288a8a387170406851c18e422e128dfc3a513c146f603691bb86da0c028dcc1b7236f0d9c17e51b584ae094c100418f831e07aa8d9d04d137946c638b882510a944e63359138a35f166484d493b830e06ea1d8c93b076146b622e81990aba46ae02b8304a353090c3a751a780da0c0a703cb9d1352381a8d2c1d90661468e1eb8cd0855f16cc66442798812103413c82aea343102420688b904f2247c157519f869a016c8bb88111755467600481851b71381e7038554a33711746515199a2161eea858c5b321614546380866d22a12fbe18a8bef0405465e385801106920554155852d0c86266c4ce890b12ae357c1038ed50d2e332a8cac5c71f05464e22f8d56a323095412c840ca31f137c322518d84a60aba8c5c05711ba02d28c4c66b0d89461e16e8fc2a30b1d843368cb90d360e7c0cc82fca3070d2c7d75181904e208a8bfc445092145f62e28d289b1720bc6c54a0188ce28026eec47d1bb945ee0948572a2f3358c4be5177875a21b28bac341062d439615190e4a2e71c5c428517180e62f428b7c1991216081a8b6c3ab0ee627fa8b5c35b1ba93c2e2828f0aa2d306c418148cd919a187a619c71100220d2461951678ed61c046525165889a1aca8b1c86918971134625516190ba457e1d2886aa2bb01c4181515b8756101a8acc2df0605455e27c85050fb94556386883496031c6458051538e1e339a8a8c75919b1453e18080491b7145362238490a29709542034cb1906a2d3434e4c2d8b3a32c4616514981da0e6a8a3c7610d354516468805c99471dac6514d8f8eb6363a855cc352155450e31a8586a283110c2374ba18e062e8289fcdbf13a644f65e08d3ea27714b422e87dd1f9e) (ReplayFast.packedGroup 6 0x34661718d1896cf0b741a98b6705f9407e9c6853d203d4fd656f8aeb15ca2b5c89f8ac0a7e7162c2c185c11f7d4fc65758adf15d22b948248ac0a7af4fb454c44e589ca11042354abb8b0e4f5c9c84ab795762adc55c8a4d278e28d29f7cf9319c52f8e54c8be327db1644555501f8eb62a8a5f1cadf15ca2aac56b847d0a7a19cc3d58d6a863f0cdc1ea8623239a13ac4498809157a0cec1aa831f15062afc5738a41144a2f8c5714abd85ba453c19a431f866e0f5422686eb06760c7c1aa85d1141616242398abd153229bc5428ac1074a34c255eca81157a28fc5708a2300224ab480f84aaa7d72b7c3ad8ae4a7d348142269366a303188c86684eb2302224c4048728a7cf110400753e585ba0c029f0d3e1001d2fce5f98ed4a7c716dc9ec53e18092446a9efc35313c54f76024800ea7b7222c74d53d9905e161c2c1803527af0264243800ea7ab01a400753d38132003a9e8c6e91f9d4f3e21f848ea79b2ba441a89ed13524ec29e5c36d05fd13ae2758536a0af1c7c4129056a79303b400753c783922c929e2cadf15ca4ec45558ad7134e2dcc8f253c3907e208a9e0c2dd18b94efe5668a9915be2bac572866d22514ef6537886115bd4eee5668adf15ca32dc574539380964e4a9dcca0313564ec2644cc8910d54ea60178033275215ec31b53b7961645829dacacd15322bac56b8e5918fe2b029d9c5a915214ec67298aeaa75f008c01283d2a75b06b413853ab8af2123a9d4c3ed063e225442953a599124e9456553a79356451a11ec23d032d4e9656e875915c54e8e5078836a7432bac5668a991cb2226a9cfd36b15d5460e521918315094e7614c82910e9d4e6e7208aeaa733223c4045397a6862a629cad16115094e4e08480ee998f2aac6638ad6a72320bc2c14c47988e20d29c7c6730d894e36549853d15494e2e3d5867317a94dc69b88aaaa7132da49c3c35305f94e16530853d14bd4e0e5218adf15d62b345558ad714b6289c23e87cd039201f41a19271134d105620b841510114e061b48ff4a6cf2ba49b38aeaa6ff2ba49becd5715314dee5748cb115994de6019803105fa0c0c0388fc106ae0fea7e7cfcf15d54dde1b792aa9f9f3f3c572537586de0bf27e7cac115be2b5c7298fcf1b7d4dce3458b56a6e32b0454c900d15ad4dbe23e8ad09b47368c562867315854db65608a990b1e2aaa9aed35d26d34da4555536b90b22b7a9b4cac11b7a2a629b3d36526c620d29b2c9ed1352394a9b1caf315d14d8617e830306da01c29afc66d19614d764ba8b3d1ca54d6e9ad935d142a166c545535d8b1e165450d535b953a2a1c2d38a16a6b313ac2355357905616229aac62f00694d4e27a874ca6a3009c2638e62a69f0b7c3a787811c36489e8899226a69b04dc02780a4a6971d649a4c66d1f0d4d1e23e853d0952256c48c521b81a238d400b5189911e486a5cbc6ef23122e5c41b534585da0e729a1c5a50b262b043118aaaa6830f841f18b0ea67f06dc99ec36706094cee4df89b4a67319fc2c485870a2a45320a5c14b0c7e04ac0595337838e4cd63db86c4a6671dac66c533187da10b2997c2c50e3a0892996c3cf0f2e21ea83ec2df20f94cae8798302a6532024401828704ba1c8c163532799c6155429f8a9aa64b009c5b492c0a6471c8c93c532185b223e298fd0f310454c764108300a60319fc0ed9300a63719fc36f86e90e3207aa98cc0970b1506ae33f871903562d8298bc44d1aa14756386834b0556475298ac2e305c24c12625cd5f12b21f7462584a8a6274c3c03684f11b8e3fac988c1b306093d8e0a981551ec54c3e036928ea3ab16bc8ea8cca9d2719fc38c86e081af035c749530d973a1552985c2e9006a07a4919530991ce036a1aec35d065d4c1e047832ea60b122c007530387e20fcc01a4b018cfe2c02980c7190dc94bfe1f783ed1ddd4bf624586e8a5f70f9c1cb52f783c20d6c38e92f6a5f302647de52f7a27245aa97ac28b1011488e28c9222a5e741b415282069e0f053c78352f18132162a977c05921894bb63e487c700694bae405880304d20b1a974c8ff11754b9e267924aa5cb0b741aa8dd49bb70aac6ed52e3873e0bfa970c2dd06aa4afa96fc039010d4b763878a3897c716cc3878be325594b6e08b8070a5b30894111826505954b5e16e835523d14b5608b925100e14b4e6dc8071004206ea5f6c34f002220f45f680b0a5a30d3c0088b7ca59f099416452cd8a12123a965c1b106014b260dc81150d712f8e5f1883ca58f2b5c5218d5115994b16170800ea58713d444092c30856109c0898377004e098c1cc83951bd204bc17685e901e14b0e27a8269004e04348718397050e0bac164877f048d06563a8874d032a0912828c5930a7a414494552c180d60bfa95fc1e1105a0cd23ffc7ff0fee09c295ec72b187d4aee41385b90b054ae61e08e18992b0d5416e8114941f32545098341141d32561a68347148d1e5664a8795256f21ec95ac6011fd525c622e897123f54ace1e4881f05fa21ec958c26d255f13d43d052ad85563dba955c1a905f91e563ca8fea847f08fc01a52878ce64a1a954c39b027203c21dbc3b7076a009a953c4b31189345e17e8d17060543fe44190fea54b28c41a58a72a29709648a5506d84ae41b2951c0f1004e04e41e0823707294a863df87c10069298e2e98a6310d9)))) (q (q (ReplayFast.packedGroup 6 0x4de2a25c291051609c2573ca9515b62b845538ae70b22512aa29d37b0d5e0c7ca359433283210fc22084f128f617ac01394530bc60e441c68271100251caa3dd37b09e20c7ca3584670d5e183408b9404a0cb0fc41729064a6f70c7ca359433089a1bac9bd94170bde4ee2a19c44308821d4c9ce8b07072250ae2f1814128654fa64158582a6f751ac2218441063e505c948947728d6505c94885ef0886110418f844d0dd65064a15872d058251ec1f483e726f64fa441885e3071e208a9bdd291076a0fa42f28ae91b463bc42f1839104e206649bd547d8b5e29329bdcac10b5e4deaa3dd41728d6113418f85e50bde506422186eb28f6362c9b3542ba82e17bc226831f28d61794a0c8443001a13c4375871d28f251ec1f481eb28564d9aa3dc89328d20feaa3cc2e5225551de11d8752a8eb2a645559443287151ce3ff827125ea1fcca1f547195be2b945748d4515d551be1fd941982825062a36c82b165e208a9dcd39f277151ae6428565063e13c4a1786af280951a601984eb25e9519e01a92a1099a1d42a02c2df2809519611b800ea8c74e7411d874f0ea6518626687d0a8bf0a44a2ec3eb0069103e09e8034864f294c3ad8a54863f0c9c352831f273a0ca42074e6190523d9a194c00d1cc20ca2a2dca9915d2502455554598bba1d3428c87d0a8af157c642440f863e0c9c35286af190a1594a2b83372752207c20754579af20c849f2545592824ab2a27c90d14e1504617e8305281f0b8c0385285868a2c7a194c00b099e503a18fc3270d5e1a94278844d250a0ca4233831f0e425044a2785e92899513e0a08637283650a64148d78a83f220463754118282209c3119411166235e4a275411904e183408b81191af20c141b58336863f0c9c1948467001a4a140a086af09e21134a0f831f28222cc42f4863700660fe41258c6f079a10641385411a7f24ef400586eb282250a2a29c6250c96192497a8034a853050419b941b07fa18dc14c828b0c924e62a08c2dd27ee504218fc327250a050430786af0c5a188c01a84eb05220a2c18f8b3104e221dc97a8f5a863f0c9c194846709e24a14311860d0232045c0a0862d006a0a2c14c84eb1802507c35793f7060a207c18f8367082a1cbaa0fc327065210fc94286af0d4a13c4a0f81411afa0cdca0d83fd16d218dc148828b04e248d2a0fc141105618b4600803505321ba2962ca9d15462a8489f8aa486534a140a083270d5e1a9464285e50aca157c9628717065218dca0d835927c90ca60a088270c5a208c24885890652324419b83771d92106c90d52c5990a0c9c2f2928502821abc27892c50c6e00cca0d8b6707f14b16a298c850bca17bc2b28327250a1abc278862d09d6507c0a092c52851514e64283270bca4a140a094530c6e35f4a0d5453864e1a94a28c82b263d513e19b83fd18de0f3420c829104e14a16942800b0882503aa26caeb15324f5c56f8aab15ca512e29e8d8ea86b21b4575542786060bf41ab8070a8232ba4a08807106ae0bf4a138cf3152e5024554542794062f94a10d3d7106950469f28303067620dc4f68bc119e62baa9fbc11702320c0a942c3270d5e13c464285e50aca157c2f7928527ee5084a088336a8431abc5b39426a7ef159435784f127ee507e397940728920cdaa0dc031283d501e1aa93e4a7ef159435784f11afa0cdc962d3f7258a103a942cc850aca0c9c35784f10dd61c543909285066e4fdc207940705c250d2942c4f116ce17942f7939b0abe15942f884f1289650849b18ae90bde17941ea82dd250a0c0c1cf941aa89712440188509285151265b4933ea88f225c5b85411881e5044962538985ba4e22a22ca99288716b42c98a16a8834fac434543f8a3600d2a1ec2dd060550ee1ab82fca87331246714bb785a22edaa1bc35727c950d69f385e2a8230b8c2075247952e0e945384327864e50440a085dd248e50bc58394338a3200d2a17c4f108d938b611c80350d1e38b29efc2dd27bd4f4609e8139001e0ba402a53a99aa63914007518180aa003a209ca65121a29e2193c4f11f1a1baca0b85e50bde4a44a0881410826460431b80330a1614641fc83fd284620a4226913510460c9c9e85181882650440a09417252217bc2af85650bca13c47c6862d104e30042c48035053246049d4942f066d50c65b482fea85f3e3489a90cd0e560dd40d9942d96d20c128c0d4110c5a05042788f8d282e157c20988270b1200d414582991802179427592910bde508c89a918106520cda209d4170bde4e6c2f2844d0dd64ee49b394170bde50442f284f1028218b4600942b09d650a4948872d006a0a641488fa1082606cc3ff542b9f1a2d6c89a90cca8530fe444992f585324bd2a13c337284b2254676541189e23daca08846ca847222c7d05421a83a4e442c28da1027a507e01983fca83b16148f985e2a83720d44f68bc110da2afc54190db1449506601881391b42178aa0bc4f108e150564408e9aa827220476454118016503ea0385e2a81b0b4482253b9a7722baaa05ca9715522b9ca04c53d0b26355a9dcd3a5277221a2a03c10d027203baa02d1130605500e1a088369cc305047308034a803133401a53ff949e0d1c50e5247853239ec92353fd95d220d44f68b9d26d14fee172846510460c8488a53f995d230b656f8ae515ae30b455553f796d2) (q (ReplayFast.packedGroup 6 0x1bac226862327721924a0584f10bd6009c326864b240a1b3c307831f15ce5224a6394f30e324154a6282b516d210aaa79c6eb17c5522632486cf08de17ac31394f28c93192436794888c934814325864909e217ac01382b710121f1414986cf273e188c9dc860f089a1bac357827128163cb44fe8cf2a8fb20bc6bc4e6f9cde0d14a3e53b988de17942f784670d9e4ee2a40cbc510691b3e23784430bba11343759495240a4d543679480a8eb11343758b89112e109419d836928ea2ba2a40caed27f91b3e23785dd0886525484a8035026a48145838b23063e1bac94885ef0476098412e948129ca2244367842b1c7e0b74a57548188de17742219495240a425401a85ef16464a4412f825d04c208ec9aa936308ce159409a831f1c865204215952595d6501c5748a6f150a4a4e949890c88df0c7c23794e0965b5484596446f89e2177c88395252a3e11baa92c5df2522548ea908b2d1fb9548617582370739547e59794a6a947528c41a50578e562f4482b551380e2278a9dfd51327364efa9aac62d26a9544e00687250e2e07b4a8991879052461aa8ec5190f9d546e16f8822aa331c5c9fa5517a73e4efaa8ad39f2a260b9441494a7277d544e221843f001a415c9fa54ab85be0ecc1b58395050e109a9c9c3b72956009a86cc2bd085503865b490d906060bf4070836900e1436686c9392a9a719b4a698cb8aa230d14524550f906a541ca7fc5af15153cb661a8aab15ae3bdc9eb8caa916320b479647ef94de2baca7f83a515090c9615e80348637296c4588a2685371c8c38a82bd085610943f7829b03de0c9418d94a6aa1b27b44d493baaa170a241385509a2260e52a79c31f08ca009c16f9113072a08cca798034a95708cca5555078b5220d2a82c53d19552be657c950386820d1451655018fa21c5c7b543938ea60e4c4114df185d637c2a76c2eb29d953fe5668adf16162baaa7ecaab0b3a52d211ec4eb047953ee075839ca9f31c74a4054f785da208aa7ac835172a332a36ac6d5001e08dc0cb54f38c4a4fc2a78cad714862aac52d8a850806289aa77c44d0dd64ff2a76c243073937dea70831f05be321427885652522444c6fb9404a9d70b7c1d99380a9d311a4a024e67a17200d2585c7cd161632e211ec035047a399c1448808a9cf0e7c9cf8aeb15ae2b945218a8515be4fac3d58dda847b08f401a5343a6862ba28aec2df07663f048ae54e58e9a52543e854e395c22a4c552859d188d391e0198e46a9c350b4a1754cd83d20cc2a65cacd15d62b5c572866b1c82328aa16d4cd2859515e5378ad715ca290c54289c514b550b6a6587250e2e1c843578c8508d2515c2b294e106d650b2a70c5e5112a33b4a6c54df903e211418054dd94fa294c56789c51475536e39294d995d6535e5378ad715ca290c5428fdb14b553562e48bf6a9a72c2c34c4f519ea22432a68c2dd06b24f94411818b13c5533e18182fd06e201c2a65d4cb299b17bc64254cba85e1abc3758c850aca2ba4879830306020e7c19d883713da2f0457594c99c8221b282ad055297d531e52f940914c152fe41b834b297d5316538940914e536ce0e48db2a987023c01a54c190da21a46db875b14d6243453f54bf94624a2c51754bb95d22b7c56b8a4314b62aac33983450b3a11f4a51883aa96729bc56f8ad71486296c77b82d1039219cca5988f6a6872bac54c9343106a27b45ce8bc10aba52ec4364801900210b2a35cfa928d52e4641a8b911da952f65b491b6a9770e7c02b8302a7172b945748adf15ae290c9c58a5aa973013c00754b79dea29baa5acae915be2b5c41a867313e652ce4dc8cc6a96329bc5758a8527d6458277bcef7153152bea528ae8a95b08d4a55c2b504e142562669094a9530b741aa82fca94f1a9441154a595d629bc542926f14b551161ad803503ba40bc15c808b250509563f282550fb909f6a228aa7152a1654511423187120e1c13e82309e23228c78854a393e626e491e54a188fa48f2a4fca8f150e4924545549d81ca003aa4dc42708560dcc6f452e9a5d20682a4cca4907ae29c2a4bc37b13c552563a682930ea5075e11a81d7001d524e3a880330489075e0eb8196a923069c0cb548f805e1f42a44c44d291152360d982fca91714f47c354898dd64ec2a43c5131b4148163139204847f1a3c11f874ea90b1a3c11c8752a90708d401a54819ed61cb4a3fc7bd19fd4e4e9c98302a8f7140c9a0546b8b3a285aa34c7c5057a4e629e6c82f0b114ee622686eb2771417e06889e520be03329d8cacd15be2bac9d88b0b1b2d2dee5748a5b2762289c59e834716f54ee65748ac10b5e4f3263bc5e518ed1066209886d1b2e36da18fc4f1063e1064a358443286650649dc86af0e421c5c9bd946928f638dc1fd547ba226512aa34cb31004e17ac9fa53b9863e51aca19844d0dd6505c2f793b9063e1064a358443282e4dec94885650bca50cca0c946907f60ed416f836b05fd51a6a3482df278551ce1f88034a7f730740074ef19de24aea9bdc2e51052208a9bcc72108d9106618f946b08824dec3579379166217a41e08c6d27f6225c20c82710722178ca29c60f1eb54feea35831f286650649bd86af26f22cc41e0944b088631a49fd83faa6f351ac9bd84670d5e0c7ca199419088213c4a2993f1001617ac0139113289600d431285e3071e) (ReplayFast.packedGroup 6 0x1134166c6eb2525031682a823d018a50b412487f10bea11042f184f1165a319c392800b01de00bc166800d00622cc435786a529ca092c7f58270a847209c2c546498c9207b282ac4f1049208f435780c5285a11043f88b2d0e4a003400586a5063e178c08691f301de009c3068031005e04bca7281ed049641544468539109a10a4133842ca0ab0b34138839f16f2515a7aec843107e14e23f8c0c5285a002c3f885f5088209242f180ef005e00c42f48b31001a1abc35284f120aa511c11e87f1018a50b4357800d08822cc400585f50492178c077802f28463d74591826110f5508e357824b09e23fac3ff8b70a1af3faca13505598d20f3439794e5057e435a3f8c0c5285a110412485e3001604340778031087e1a943f894e527f204348f985850b1a51c23f8c0c5285a110412485e300160434077812f047a13c43068027087e0034357831f089a1bac39194231eba2c1c59187f10fe60984333842b20aa13c4086860d23e6162c2df881f22320c0aa11c5e3021a03bc017803109e2009c226824b0fa6508c82a82c316d209c282ad40b15d2531c82a94c4a84713c4086860d004e47cc2c2858b0cb619642df881f101244649dcc26706054e4e5708a93271a355a062c6af0d4a08f412484f1018a3bec272800b0bc604349a653839dee53c29a6d11305be533a904c82724114d0e267800e89d71784a2940c5847a092427884e508d6002c21f85e3021a1abc889940505be509c88a8071018a529c05d85851061124e0d98300847b092411e84eb0bde17c422686eb0926538400584410886178c077803129ca368c9cf8aeb15ca328c5664493847a17bc18f844d0dd64ec494893b904762c8a11ec23d0bca13ac2f792910be20924278831f0dd61a94357872508ce14eca70934328a603b42f080eb269a124c007939304660baca738394a69b209c00782eb294d124e3048493287d13ae11e824909e21c847c692bb26f2002c39391351ed617942f792910aca17c42af831f089a1bac2f19465269a03bc018802f09d61f4ca1187eea69b005c9bd80eb269a52240b880c92705526ea0282df04be5422a44c88b05860edc215842706ee37a2a32c23d0e423dac12485e301a613c489a93790bde4a442b2831f160e2c8ca4a94770f7e1fcc114826104be00d40978e4906062bac1678389a77e0e22a0ec66b18554efea448a8487133904a6489fd126e0e245374df78ce61b1a11ec23d1bee1ca29a1d34328ed08f62f792910be2157c12484f1089a1bac9df823d1f1a160c40e946508824a4ca0e5465a77e09242af84f1047a3e342c1881d0bde4a4418f844d0dd6538488385e1252751dc9d8423da77e17942f792910abe0924278831f0d4a1abc391846729c2362ca3285e301da03aca8f881f001e08dc0cb929303e2224c019823ca8cb17848bf91070b054efe2f78df70bca4a442b2844d0dd64efca32872d27624d8c2218441164651dc12f9524a9130e9453754658bde37dc18f844d0dd653849dc93b0a8a7178ca908fdd05da4f9a9dcd29104764ee4410868f27923f729dfc5ef1bee17949488249063e113437593bf0882110c2f1872d27620b0c5918e4304c2526a9dfd29109e20c7ca7083b7165e0e5c1ca80ed28c937de2338df6a7734a443a993438bc2548a949c2c3076e09c25a8c71708e12cb63908470856b09843a94249965a2d44317862d0c46092441382b50bbe1774278831f0dd611c435287170e4a00d4a7295191662319c2378d791f9f2b94778cad714862b7c5428a5b14de4f1c5a38db2965b17bc1248b510bba13c422686eb165a3e3489a8ef098ef0edc1cc4b2da522092441385df063e529c2338b2d29c12d462788b510bde31dc2384c679102319a63bcb510bd22cc49a184431c8e17bc15a82490c1e1bac38b945917c52d46278929308e24a4c22686eb27622d449489343049231dc38f8017088615942af9293056a183c18f8b23212a098412e8637027e04d40648e4915ca2b045558acd150a290c5138597232d39262158849084931de5a8929125260ad422686eb1c9231dc7e753438bbe0c7c9a14c778bba2c1c3a8823b29c12d4694985dd089a1bac63b844316a24812949c2b504921774278831f0d4a1c5c9498e491c8e1d349dc846b2a2a4efa9dcc5df063e119c9489343aa465382949c2490e2e1a9415a85dd0c1e1bac2f2862529ca2f8a15ac2490bba13c422686eb0e423e3489a84710bde0ad4778c62f1de22d46a4a93b0856b092439084f108e217bc22686eb2762092439084f108e2179494885650abe1c9c00b913526f21c6c2ee831f089a1bac5838b23212a390c3f9823b04c2097c31b813f026a032421594df29a20c1419d8ac115562b3456b8a4314de52dc52d8a270b2e00446a0424984920ad42f494528d9f0a4c14790cc8c9b03042124649851e542a15ad3b909e211c45748715049231a439186af063e177c59882b526aa11bc2f493b90c1e13c43758ac1272e290c56b8a8514de20d43e58b711fd627ac51387ff16360a3c6d991cd14b511be1e08b50856b4ee414dc44d0dd6516a124c6cf056a4fc4367844d0dd64ec415a86490d9e4e7c237935509e24ee430681190226008400685df063e113437586af1a56092414d8ae914de2bac9cb9343150a0b749494649a7720ad457694ee856b1b3c22686eb2762))) (q (ReplayFast.packedGroup 6 0x53220cdcad715be19cc5218aeb15d252ec52d856905a20d140e48b1f106e0f8c1f083d713da27cc4f5907b115626e458d938f247a0c543da847700864d0401688c7113a248c46b822f1182066c04282b11db14ff616e882f1af21a0c34286a727c24c72949c6ab0189127618f86ad093a4a4c7fd4fd1873642547e8539387d200d29c6c4f50f454d9e1da8263072912765748aeb093a0c7c35692930f3d4bee17292faa5270b7c9fb5235871e13242f1515d8a6220228a4c68122810c7e18f914922ba2cc42f483c118da37ac44b515d8e5e452618f872318d243fc8a4881d0d061a143538ae914862a14560800f069616bc83e85ef00ae4f740318a991756174499c8ef6a2930c7c07091419eb21ae284ac2ed22913d660dc8b30863f038418f91410d02457484a8f58a2bb1a04175910f0486457426384cd0e9e06bc01387d101ce4e74a764f59a3123d640075095a12a47de2ee94e49eb30bb407690630bc6518c9ce84c7099a009c7ac8034a313133c225874d0a2e53928aed10f0486065c266874f052e1f428a0c31f15d244f6575849d95be2b5c57287ab0ce64fac89e86eb136a274c4f686c30fba127441a50f795be44f45724bb385be03b45d950d995ba3484571506381da3f741cb85e32522374408c8f8589ce183218fc0e10dd60c7c340835d1bfe00d456b8ae920c6183c313862f26c62b04555883508fa27ac61a8f8524921ea44f38ef6a0c71a041ae8dff006a03ac16f86b9037206c461485e3098e133c01391071eb2003a815c36926493d6609e811700a93d3629e92889d67438c3064dff8f8240aa6fad39d1bfd37462f39234929b16fc8c4435d899a1efc3a6431f8e46290c5748adf15ae0c7c307939f01c21bac86c894d29762aaca7e8f5908fa37440de883500e627ac61a8f851e9a32ac3da85491d66047c03d8129144e0d74542834b20c60d5c1cf910086bb0f9c1ae494d8aa22b5c3398aeb14862ba430787d50d26188c316862f158200d42d78273106a27cc4fa8be5115625644dc899f1b9e3abc6fa8a5b068a072491e938f0a061ea49878a2700224b444a682050a3a0a7412888091172224c48f83ff056137d6172882f1b160fc43418685001e03b46fa9232a1b32ba456b860f0dd64e5c41a89eb186a43645558ef71955436656b86eb148619cc5749397106a27cc4dc933713ea267c4f68bc117ca2bac307837d0c462b046e78eaf10da21a431f876921ee053494e50a387d243627acc5e515e50c7e070831f21464a440dc8f58a1470b7c00480ed00d22ecc2f690578372501282ac82f25e23d5a7ddcfdd252137b6461891d056113ae1359290863f1c8c37584eb063e37b4a5d83b305be0f9c1a99127162a0e5461282ff214603b40dc81b100e202dc1238e49851e0cba6f6c31f07fe13ac9cf872306fa1bac6f68a5b15ae2a6456f8ae91582290c57581c90ce615f468989ed13e627d45ce8bc11372267c43688690d8e1d9c94e81030202157424b86449bdb20bc1a98d790d4e309264cc4c900691fc601291f68afb16a4a7f431f89d64e7c391837d0dd60c7c5768ad715322b7c57494bb148652d45558a8527fa19cc183834b038611f4822844f20a2010416d431f89d61c8c07086eb063e0b7c41186830d0a1a9c9fb860d004a4f245d9431f802e207440f831f105e1ae40cc81b1176615f45058ad70fe22ba25d9c5e309ce444c2c0cd2b07360a44123457d903a03b408685e101d605c42c0857d15cf112c0074581903a003c225858101920be406747f19486296c51381c925a11b567ab882289d71bac2f385eb004e13ac88982df03724454181833b00ae2ba441b89ed173a2a6481f8aaa89d703842f385eb004e0c7c88982df0372208c18186830d0a4f742c5917f27f50e262f180ed046e08cc007848704790c7e40e82cd83721ae2124c36b13c5038606280e109e22d442f887171ed609242f182cd23e611b400580ef025e00bc0188825226a208c16780d3001a3e342f79291063e13ac591822904c20974724838915d513ae38d871f0e2e1f3c82b42cd818a038441284f116a21c5c89a8f6b0492178c2f7844d0dd60e4c9d8423d806a03ac2f140e1847a17bc2788471047a17bc2f480c5059a538421f85f5049211042f191f3001603bc573812f005e00c40068b3109e20c7c35787151afa2dc47f5889701c2207c98d87cf16460974a3a42cd847a17bc2788471047a2cc41e085ef0bd217d406284f10d5e1c54636846b112e002c8ae429b958241bc572423d818a0924278831f0dd608f47c682cd29c2002c22085e3021a47cc0778027025e2b9c2758b2329f2098412e829b0bca2244398842b25ca52ba275c4f11f1a11042f1810d23e6002c0778ae7089a1bac23885e526cd0b36124831f0daa4a4427586d5018a092411e9291089a178c07682cd08863eea36ac23d09e21fc211ec249063e08f4948846729c213ac11e80c508ce538435292910d5e09242f180ed1fa21b54a53423d818a1c5438c86af0d4a0924278831f089a1bac272846b001610fc2f1810d0c1a08f48f980ef28b62b9e4158bb2847b009c2f1800b28f251dc075939f047a502c573915d298a52fc4f68b9d178221a4a4d805719324ecc69f938d29c532669c9855d1bd908f69f485bf1af50316278823d018a11c23f8c24923d617ac0138c992282) (q (ReplayFast.packedGroup 6 0x2da41619539295e0d9c5d894e7036652ec32e8305002a325422e805700e254c4a938b7b27420024a22832d15763bdaa85c473180d529e3c094a6a9ff0b7c1cd515995d608fc0cd8acd15d20b7c1d9915929d6289c56b866b0dd617942f8929115820abc4f689f313522f044dc80c51b2e2b7ca858e1b047655041cd5159953208fc1d98aeb03362b3456b866b15d21bac8ac8ac10fe2169468989ed173a53fc19d91ada35a315aa7fc19b159a1bac5748d1313da2f046cb8adf15ae19ac4d4913d047e0ffc63f845d0eee53fc698553983361cb2a8ad4a5001d53fe1be83af01ee386ca5280f729fe009a8accacd2a2a54e211fc23f0c9208fc2f4915926c3066c2f78b3115821bac5748a991a2627ac58d85a5049a29bc5428acd15ae19ac39681f50366117462b94a91aae296ca5b9021068205dc73e5159847e35d62f785f3166217d42f48ac10dd62a640cd8acd15d2344c4f68b9d0b4a0b7c8ac839b04be501402b8d74a2b3066c16f80ed26c21cb211fc19b159a2bac8ac8a03047e0e7ca9d94c8aa8317840769485001d54ee575839f19722b7c08c8e1b294a444ca7fc4e727f7443c9fd54c593da2e74672423fa2b2280c0cd8acd15ae19ac5758a85159a2ba43758c1d121a08fc537515983362b3456b866b15d21bac5f2883529fe3f462d48a98983b2bac57486eb26d639649d8953b10d2113454c8a0317ca531211fd515158208fc3ab87831c364a4408b8a990b4a33640cc9158847f5454a528fd1047e54fc00784cd18393f460759541252208ec7e8554181d60b7c695839b027a090c00780551f0b178c08b8f84aa7f08fc01a800f04824252a8ac5eb1ba2386ca8a823b294a1efc3e09095006a003c075953d85d60e6aa9dcacd0dd654e622e93b0aa2b08eca528edd2a2954de1438808aa6b0a441cb553384660e52a98c2c50bd6386ca97c66129bd54b670d87c11cf554ae1db83e9085554a60048070987b30f44f6552786ce06cc10e55258b5e20d2a91c82f06b6547e8d286e7001d54660978034aa2b425400751a585ce4692a85c5f1298d53fe37589ab17ca0314a62d4c5106953f617283e729f30edc94c54f38a0613ec91454ef998620547b254e7858a0d9c4478b69084d51c63c19470a98b1794a6254e3877606cc16f82fca9c316a4538536183664d8211fc68f06ba08fc01a51ab833246aa973c00d0d1a4b9a11fc7c1047d537e4478bb0a98f1a34267844b19be398aa62c58d15fa282aa5fc1a7047209c2330c1630cc24a849cc54bb86e605ac21754b58d1a133c4ec4a7b94ce243453d54af911e058c5d8544fa89e297aa53c4c7221d485608b8026a0c70bb483192150069529634684cf06ba37fc11e5489804e444ca3ac1170609489e16f9227004d51c61dd82c1047606cc138546581da0bb48318bcf073a18bc12080349cef1a3c1758e76a8b7443c6f884c7076d515e1769062a75b08e49d65091905e4242a29c2df22264a62a16c24d004d4e2e27b863ca59327d44cf89ed135205542d9918f0c8a137494b49dd8d1a27728c2cb6905ba0f9c893839522b708ec013514993da2f048bb4d11854a456a062c6eb089a3444062493b84be24ea8a0d03710d944f622f87750d31435e0a9864482db26a45e09184820f04bc083816c9c072f046cb4c958b5216d450a4c6f9dfa0cca3ffc0252591127664a93af29510c7e1a5834d1419066e0cd9293093a066c18f8c6f110e2b046348ae515d22b5c94986eb15be1eac1e487ff267e0d9c0db82fd0a5a208435c87570f321f7403789d5153230b65f292748fff066c18f8c2d18d24e2a24ec6810f0a450218fc31f03361274324c5f31fd50c7e574819b25261e3c18f914915ae1c8c5218a8514de0d2c37585e9158216bc41e89eb163636cc52d82dd0f1e1c8c94985f3166217d42f78feb03724cb486b87ff0d720c0c004800b049620749ee864905220ce2616c2dd06a60f2457acf5905f9127663685e9112d066e949849d03362b5c5748a6f15d62b9442e913d28a606dc16e835529523f241cf8adf185a380ca168a0317ca2bd289ec19b093a2ba494986eb294a514c89e8681036e1ae43c38ffb022e5122a29c19b0e5d511e34084cf231250fe2f1810d1ff5376e1d28ddaa85b1634417947d2672509e341868527a53f260db86811f921ae2a05c08b001d4ff616e86b906022074341868527c13f1e3568fc69ff31ab43c38ffb16d23c9e035830497df19d43614b418eae2d0245ac8b51e4d0c362ce847d061a37720cdc49d25261bac391819b0d021df456b8ae914de290c35c8199037206c492584c7099e009c879800f252203940338a99104601540398bef28fa2aac23e905097df01cc5748ad714b620c416881c9068a02345f78011144d25a66a9800e856322944b482b091af04ac46b4b1f8cee3fe22bbc59d069e004403d883b13d627d461a88e30aee235e09180b2856312ac25684dd0a5d066e24e87230faa1bac56b8ae914de2bac56f8a430336235ca7e8aab038e167441a89ed13e627ac5e088ab137230d468f87b529922aac2ce847d05ba0e7c1d383a507522a141a982fd05fe06640dc805705622c7c5138ff515323bdc828812b19552c7e2ce807b17d90ac65428b0f005a22e449184d705624c947368a2691af1c8c53786eb27fa0cec1a98837150a27b41d288c19782) (ReplayFast.packedGroup 6 0x296c82f8cbd05a2072451389bd068601f48264b7b83361c841248aeb1c8229bc39386eb16f6179c5fa93d7155611f477b8a99159a19ac52190c32b1256325bdc19b15d61c84537872716f62a147e18a0312193f0e54c8ac10b462b3422e8a4312e624b49b4855d1b66209c02b94d114b52dee0cd824915322bac56085a30e422b3422e866b1c8229bc3938fc326ba296c1688b7aab2325046d9505f80da0dc42e3905e9d2b172474a501585a24052ac5c91b123156261b58b69235520064448727002e0ddc0b585c9019e199c896813d1001560e0b585c9019e44b409e8428a357117460782cf11f2269c4b78b6f23561562607c45d05fe0bf402b8199181d4d763938721218720a43e650a1ab12161a3e6c3590f993f0e413836b1c8a3f0c8bf85e3021a1fc470d81bb25ce492c007804b26393f0e4138e4523d6508c4ee925b27ba131c3f8860d023236b23e6ce4505ba5344411911b0d1a4f72124caeb04921fdc070819b1112222c42387210e4e4d742b3805714862b3456f8ac1150a365c50188df15fa289c00885b10692055405a424995ae2bacac1824903361c846d1939b0e4e1bac5668adf1cb2561c5558ac114de290c3e688291d2e0d6416e8a2713ca05b47e18943136a2a1466383492b163c823e6c47d1486296c65e87cd05a226d44dc845b08a223dc4d48bc10a923df48614fc386d620a474b82dd02da26d466381bd16f242847e1558f9856380c4da558797d6561c95d558d950a2d1c52d558b837a0f547e1558383361c8412493b4a7233ae48e4535d83361c849da4a5195322b3422e935c8493179412447ef88ba0e94585424983361c8412486eb159a2a6422e87ee8f9b1f344d38b7319790c8e005809c8493066c39387210dd62fd49c885e51556368c9cd958315862b3c5478ad514a211743b0853d0b2220a41af8f8711360b3c02b833306620c8c1245583a736560c1af847d1052368c54c853d0b2256168b88ff10aea06f44be8331059e25aa9c8c6eb03361c9c5fa85e5272256145554bf5904e16f45fa95898b06561e8bf925aab0b3bf4ac1c5692b034e6ca5953918336506cac08aab105216f45fa93910a1e496aac0c5e70336506c7d387211b461bac54c853d159a164422e89ad03324e22528cda32736299c5678a5115a9522e2c98a929893164c624903e94a32b0c5478aa114a21d8422e82d12915496e92d85e2aaff01f41a18314aafb1e6c0d786b8aaf72cc443982ccaaf3144c269557794fe29546d98a3caaeb2ae40aa8a1eaae706dca034b1d87ae2c72489c0310016132407785e284eb09ac0858026823b101c2048275023a244aab8c1b3295153766db94dc95cf145c2898ae6aadf015c81f556d8fe250faab5c25f164550fe267943f25cd3c760da8ed68adf19d433b889d1fda3c742b7556990421a9c17e55578d02555a7e4c3671f9139563398e54aacf13344ec5565899a27c2595cb2b04c20f4aab1c133027a033aab0c36703520c12a18c3672861557e08183aea6a7131c9a9555d857e10928f6c44f23da1b1a5a3cdb3168e48f2aadc68106b9556627385e2aaaf1d3c86a86b8926f386c1ae41798cd621744368a03135644f44fe893712e6168c22e8b6f18fe15542ae8777103215041c3838501f605e48ac49f993d62c6c4f989b913da0d140e482d113f126963b289a49f77177c7dd55558fe22ecaaa9c9e3060206b494855518d8e0c2c47c4419a73610626c1c0ed1b064252aa7c74f10420e72aa6c0212521552e40f82feaa93207c03593caaa8f0234007554590421a3c0dd93f69ebf1ecc3eb8f5f161d550e11d953f1646003aaa0c5f5162d35261a083df1a9154fe11d9094aa7717cc1e1887aaa732cc443982bf084d54c6147818d03e5547e09f8636aa0f09ac133821c85671e3449f82b324be1d4ca73c5130fa1531e1b383c90be62cc40d982bf2a4e4e2417e82e103e60a54147842710e609c2a5dc367079217bc59885f5282306cca08423f8366009a0cdc19b047e1ca2a57c00f26c303b4a328bcf267b0fac9c95321a4c64a426bac82f2a3d065e121819699d71a3c0cb4c1d821e044417f423f847e31a411f85e9183a08fc3249360983b08fc1df8d74847f066c5668ad70cd62ba43758aeb2a7233ac56085af106a27b44f989a9173a2f044dc80c5047e307454c9321159930762d7845d18ae3394436855d03320e7c02b933c847f1bac5758ae919d62b042d7883513da2f04542823f121a29ba11fc19b047e54e46758c1d15ad51162f88e1aa6ff20247918750983b1bac566860f15d22b042d7883513da27d44cf8aeb0cd626a46618a8526fe4a44a388c1ca7df2ff4513537f97822e745748ac10b5e2bac54c8eb108ba1f2c7fe88bb26fe157446893a18a860172675c23f0c1e2ba456b86eb0c462aac67585e5153133ae2ce950519d6541a460c8c113d946b6316862f2a7d0cb64dc8cbc847f08fc634819b159a2b5c33586eb15d246b456095390b5e20d44f689a9018a27cc4dc8bc1065a2bac11f932186ce19ac2f892911b2e0f14a468adf298e43ca8d6c5e50659456655d88b696f72a645558ef727dd0cb654c915915d608fc0cd8acd15ae19ac57486eb065a2b042d28d1313da2e745e094c9073e1cb41b391ac95773b149908898865b2a6411f819b159a2b5c3358ae90dd6223c2f585e71ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x296c23e9014937b028c444882910a123de78688f687ef1064051888910ae17242de86391ea226f45618a7918f2293c50e83d7067e14f403e82d108fa0fda4dec4190146222442b85bd0b923d442c692f1154211744de52f19112215c2de95189ea329c450a949914922a1c168833f1ea22cea93dc19916dd499650488af23e148fe2f187f109ce499491f860c8833106456b5213a25220546c8441995d610647208ae525aa2b3262fc5c110a929361bc8a2684eb270417f8301275e09d247bc53d0cd623dc59e845d0de250749a386990f52484a4e0c04b021201c220ccad71582106441390a108321fc462f888b24ca163442592f114be29b4532927b18fe29a43ab92e7104e391400782e305fe208c9ee89c114994bc620c85c118be212c3f8888b24ca2a64978932482f30e943788178aa730b3c40c8b4396860bfa978c82705ba0bfc08b807100164bc404c86e709222de414a803107f1106662f888b0832028ca9c8b679052305a20cc84b0b9a29bc2c68a992aae55a416788190b1a1fc493282ff05fa015c05e811700c6155c5bc860d12e606142788a03001e2bac5b38418aad3561c54c4c5f8146317c56b956914de2b041ac8a99264b4c94575556990a220a44139568ab0f2bac5668ef71c825606335845d1f2555a65379557aa322b5aa9cca6f2a332bac7208a85159a296c77b890d0cd60b448015325959a1bc454294b7074a05e262fc36b0146317c162925b2a32183292dc4f52649317e0518851104e496c5c6958118be2b3292dc0a324b60b141ba94d72a330464089842ea9af386c306932589da203292dc0a306d6496c42b52b3878e045caa5525b8b1a028c5c28827103e20741b587f1002e173499280230f02139c9a98937292a178c92d87a92a32031c02b8ad715324acc62f86ff146d4ace5558cdb12de2dcca0e8acc8147028c2f792b2a9ab17cc5988feb04da21ea959c0a30336524c95954c78132446aa49d41f0e421c9494986eb28c2192441f8fcf0f0a25a2324c64918d9518694988290d45511ea498ae4a8232cc42fa85f306c6319c1e682bf2a7210bc1f7816e9f273e4c2aa52b3814617a4a2394612822524c56b40c386de4ff463388812976531c9598b311882030c9315493959a4db45558ef715323664560541183360dbc0518827214217cc2fa8b310b823faca08548f8eb2521654c913b158151860cd80a327fa1caa95ed3fd18ce22041b585f507924acc59892bd281f09b4931940f05f9511e0cd80a315ca4ff643e932d16611a8e39283590d4635e2051c0a315ad45c61ea91709ecf4fd4340956d1ecd14e644685c902d60ddc29c803122594f167868c2aa76f2b345728a7718622a629c8c9730ab94dbe978800ea5ab2a643359128a4d74edc56651db852a07ca74fcfc3159903be2f189d900a603bc55bc031291d29ae3358acc949b1a3c92d9423229a145ca4949c1a2fe508a353c4f50f4d09269078aaa83af29ac5528ad9147a4dbc52a8a7f0ce62d1a051c19b03ae1c945268249014603961b594d88147075c94980e50146207440f86a68147066c07281d70c660924949954d2b0e028c3758a4d0e4a17949cd8ae515d617b494881b9209a01a42b08853112a2da4007956912261ae424a87571d3e12c456f8e55138226fc4db89d31b7e2ada319c6850c6541360dc931d24c61ae2051d2931ff6028c4b44fdb867e49aa249c2e11c62208c0c8950683af066c82680e504921bac0eb95871b462b3456f8aeb15ca2aac53b958e83af066c1b7824903ae50bc07084630f4e159493141d78336561c1b782492a9a2d9c249800f0d1e0b840d493770bda4a445b4811503ae5214a308b2a89270b8c034849325212d9e4ee8913092929de3d58ade949b03940cd835905ba293494987250d461a9e3ff92908d471a9c35193fc949b066c0728249149a1794375872b15d629dc2dc8ced0bda4a4444a81b316cd29de6d18acd15be2b9455587ab2b1d293616e8359105239148618e3f001e01a494881b327c928d651a8a4d1fb629da072d44701ca066c9e2872504921bac8ed8ae527ea408c77851db8336511c41380e5278a1c94124835905ba3ae49c891db0372446c04c93f51d720b741ac902324ca4b5417f54b396d23074214544795d603949cd819b278a1c9412486eb29664e6c414835905ba4fd45728a6f1dee2aac9eb8a4315be4fac23e87ab23ca376c4dd8a85123653542ba91db00e6446a7f7d1db223503960cd93c5252609247f780e515d53fbe3408827288e4c7a072c249278a4a4c05189690f123744072484385c2476a0b3c3710b9201ac0b3921a81cb4f14124819b2526028c4b486ad1ff61e1cac287250dd62b9477b8aab14862b0452d94d70a5a0dac5b48fef060a01ac51340a3833656143408725002e4a4c40f88451086511c3ff8fc70d7206c492584cd098e555c013802f001e307403380e5225a028c02a49698d021ae48c481b112d1555e3e89556ab0b1a04a145391904e0d649c853c5a78a2b32a65d3dd13c54f1612486eb1ed2532a9dcc26527714ede54c845d27893f0e572876b15323f0c542535d9052561292ed25d10d14136124872a9b3311f42968d989f874edc6bb4b7b8332015c9f2424984922b5a4decce3181629ea124c24903361c9c00b87210dd629bc5bd9587155611f45558a432186) (q (ReplayFast.packedGroup 6 0x1a8a2bbc7130aed376e42e8ddaa5474a8c07a500d8b464032a63c2e9298d20064008a60a873144ca80458185be1602968c5932871436e2cc90da97db1c4c5f652c38b6a4b4243cc87925852c9e3a38b26a4ff009493f5271839249c284ec6ff21393f5e16f8fd6a14319dc850554580425512aabd57b0c9152ae1f494aaa9370094a4d501f8aa2407a194c68d06514fce41393f2a61720b498541ab801a06aa99bc673266d4cce3809332aa5b216c2ed5255801a4952a93c0212a5954162c89504aa330afca9354cd905a53329bbc2e126ed4ce640e933899ab1a2c66a52318d0a48c2856c597215948ce4179232a24f0b7489354dd83d23bba732c68f1cc95356342957ca7830d4c9e0546b906651aa9d5c51527552c064168b00a5970b849655239806648e288cc56522313e9633f8fa49d8709bc7614f038f0a3c0aa60c619264b053431f50a18f66072c3624c6d8f622c3a5ffc7b7039e4e3a0ebc77d2ab503be0eb8c6d2486028c99285e92982209ca4c90a1109617042c68ef915322a145608ae5159a11742968a2702aa490c43b887317fe03bc02b90f305fd03be34684cf25ce208c2fa80ee9f871a043c28fc2a98331b499281d701464db46cc94998d021e147ac86b49de32b5c77886f914853f3e5558a6f144e2a1477b8a5b05a23f945084c6d98da075c4398b310be6028ca4c81b91f9d526663681d710fe4c94a47cda3159a2b5c56f8ae514ee523a7e7c6b50d761a0c2354c5f904e317a636c0a314ba075c05185f30bea2cc47e78c6d0f3209ac7f486bb26b31a0c6424d9995ca2a645668aab15ae2b0477b8d989f9f075c2f99325014653547f59359257a31847e7535986de4dd440f8850a2771d6489d52c590fa17a4962532583ae17a49924bf590fa31b43c78bf50d062cc413582671b4e4d64406532583ae21f405192c58be617d45988bf110f6099c8f6c80d0a1a14da5fac5f30f1e3fa213ac0990da9075e0eb8bf504ea0dac8f652b387ee29ba8f6caeb04ea0d64537836f06e20cec56b83f7950a2b0451394b714b6290cac88f2084eb075c41380a310a20fdc13a4b4b836e52a4210c421044d09d65758ac114de028c0eb8def0b822a14513890d141222bc8f8827514b50fde44593f503ae209c1fb80a30d0255b44118b610312003c0298051179e1244a1141d787ee028c0eb836b169622345dc881f23da179c5b451ed85fa3d9e0dc8dd096972bac55583f723da2d2c4148f66a47f06dca544cc18a923302888c6811af1351e0d891109697075c72091ed07fe2b5c5378ef715324db45728a5b1a8e0b4454c8ac126da2b5c9b886170c3214b437b847d1695351e168807d247e25f46a3523f973a2f044b58cdb1ca219d433b8059113147b605183f703ae0dac5c2881d25661e7c3068b0b89e21aca0ebc1d715d527162e48b0a83af075c05189c5209b20a41ac8a5d202b196c42a49c594de028c1fb81d7202a41344e294d8a09b3bdc56b8e4114b62b7ca5882d12931405605188891d0a297400a93831e5b06dc1b79111044e088c15d81f29d0b17241b8885696170de442b4a7f903a178c6e884e50f261aca4e2c6812649075e5758ad714de2b0405183f7138a225452e8a991d0a40540eb49c594de028c1fb913f138a20a41ac82dd10aa173454c8ac1155639049b680a31e5a1a0c342923f161621b453f800e961739045018b0b12e654e46718cdb275e042c2268057209a009a796c53d1c824db493c8a8515be290c486847d0ce61bfc50189fd161625cc4bf89b71e5a0b646718b8723d927169b689c5153144fe340877d1f871acc752c6b509ca06e40d8924a938b39047428a85138a24345258a031d4a24b43be8db31faa28c2742c6811f8529fe1cf8a3580c60bfa4e2ce41150a24345018ea512e61df48b28ce283af4db405181d7146a2a945258a73074a27149928a30946b217451a8a7f148e11f4806852d0dee0b4430b861916972d2c4cd8a030c8a21a47be8f7702ae1dc47424b4b8a7a25cc4bf89b7122e336c2ba86750cee00e45a5889d0d921ecc5874a358a7a24345018a05140e25cc49689571abe267c671844d0d6e1acc0db87572aee11f429686f71eca12b46ca87e70c8a0aa47b141d790ba4b14a6081d7140606dc4b986b7089a338a0ebc1d7146a44fca6e54998ce6400a9a3c1b116c14c960db8fd516c21e24a1f52f1a92a43543a9427585ba09d491f5015950a243450488af23e2296a7e1ce411d4a3d464868a849d4b2c2c65fc2d114b52c2e5018ef715be19cc48b4aa18ce62b7a4dec6830d6510664a08a1087ef2bac20c80a3137a2ef41fb4a6788ba2c2a4decacd14de26f456b4a61911a172475249bd88320fdc44680a3171a10641fb888d014626f41b5885687ef2b3453783f715ad2976414835910a10fde1fb8fc294230b4419f8cbe87ef0fdc1b58a1091ef164447b4a11883222240518a11104e29162de884e94230fdc1ac83f715424e14522837114ba29845338a1108060dbc5154aa195ae2b341fb83710cd621745504f0d901a202c3c187d2937b21742e489bc91ef14f433588f687ef0fdc5374c79837a26a493d822287ef1064051888907ee21745c68ad7159a028c20c888910ae17242de89bd8cd62a82332c2c5044a089c0c281f3052e0a54405866508590fde20c89bd07ed2a8677b8aab144e) (ReplayFast.packedGroup 6 0x573e4198a511b32572c16f95a927fa0dbca3895c501da0d7401880892b6e57369ad8e5b222a015c26385e30c1e0c6e54c853d06350d7607683fb006a0e5c761835cab6f03b416f80310112396c17d90951c3e56da72dc0ed00aa396c831408980c6022402a55c5906629446cc95cb05be56a4ae2800eab971f04120934eab8b133c6cc883314a20b7cae28031047a387c88984f1092a2772ae4c63f150a571e0aa8a26ab8b00d41fd89370046514a6ccd4a115822a642c78d98ab8703b416f911305ee131c02a8e5b0bc5570649d81bb04d64252adfc3bf166256f6a9f800eab774d4c01355b9898e444aadbc0ed05be515c2f1838b098e56d690a82feab67210441155ad83662cc2ad4c8291d8e569671f800e8f47008c01087a2ab2f1a0416f81b1032d52864198a5115ea5694ad487212b2e5284ad695b30d0a3d5c3f882df176603b472d858105ee0152ad9c2df2b6606c49fb8b62ab6756c458595aeab6300840dc8b62ab5f444c01380e70b0156b6a5095a52b521c844198a511a8e56ac585881d0b9a2152585c791161556ae16f9113222a0bfc0dc89c10b01528654c95a910662944a2c87910e420dc4ad2959715ea4e7c29e8ad715d64db456f8a5b0ce633cc4da84f10d7606dca508a42ab2f1c844198a5106b220a442a85cd0e420d646a3937b0d0620a416f95ab036e565c88d55ab8e420d646a3958d286d56a6ad2883314a22bd49fa55a795ae2a145758ae515be296c52193eb14ee1be49e389b319cd56964198a5115ea0b7c34095852b4a1c840eb957d0efa37fc35a81b1037213c4a299113004e50cc1fd8e1f001e019c83155a59066294416f868128de561452d93fb28a60f54a2c95a506762b0456b8a8515ca289c521807d03924ab44a08316ab4b444c16f911505fe06e490a545986e23d629fdc6810f0e131ca4a94e528b212f49fd546f8e4a0dbc93c4f5985be444c88a82ff037201ac0134af585be19241df95a515ea21cc2f985f516623d64a67911501da42544248bd9046651bc35d4af5877e0b7c1ac8af4ab4b1a043c28f592b471ae407086b4ab4317841cc506f8dee41ba45ac959116a231aacfcfdd048d56761ee82a30815566e172937b169e1a0c007559990520b941984bef89022fba726c47d1c99565e0458f56ab2b1bfc51d557d8e423d0a86bd0d7117155b615187dea927133c11e52bd899e1d5289fc7f10d4d429643e85f30bea0f0c5f8887a8ca303bc31386251f9e0dac446872110ae44fc328864f214a0af42168299101542963e983fd292533d656b80ef0c4e18947e78cf515313f3e1b5888d10523e5c16e8efd06621944852803499eb2aac07780c31f9e183c29e8acd27ae296c3358cf48fdf1724896416794de1fbc95e816715ad4af643f864894d71c947ea416794d619a43398adf2afa5614a6c836f0e4a52647ea9279002a3fec40f816694d703bc54c8ef715563f3c3078a6b15ca4af441486f722222f8a95ecfcf2ad929ae44487211d0a2974513859525791fbe56b85e915563f3c53587ee9f9f217457547ef8fde3a7e74f8aea8fdf2a644448fcf14ba447c37590c3150a2bac56687ef15bd3f3e29e8889150a296c7e782d11d0a25ac393892b1b66290a528ca5115d1561e5ce8bc122c636f2a4cc1b71a8e3d82a23c7851eb2526494986b89ec3089c111828903e524a60aa833f142224a485f4f438d023d0a528cad7288e3d8452886730cd62b34abec721227e2b7a18dc557063625baa59c721227d29465288ad6a88f511c0774a5181de2944a23c60f26e22b92528ca6f1116030ca238f15171a447c37590c314a22baaa23caab0186511c57554938e42222c1b58b851006207c3c894b30f3d511e54c885d0a7a03bc307936d19ea296a9aec6f115994af652d957d144d030ea0f8ef901864af267ac2d119e93d8656b8a6f1ec219cc335935d159a524ca4c8adea6bb03bc3078a9915562a14575880f074a21b4501897f2a093d8656b8a6f15323d84555935d01de391c6e08ae5230e2f440de8ac100e614f4307858f0ae626044dc86f7198d3d865558ac1288e2a649ae95871ec2524ca4c95939de22b927b0c0ef15324d743078acd1ec22b92ac8c9e32b1b018c007544795324d74ac3944706de03bc7239493036e351c0f9821f21ba0b2c17e826910423f52a23ca9926ba511aac3d58701dd562e50e8a4f19f325ec67c8a10ab1344448614cf3973a2f044b58cf32a714d7607793fd1c8e3704ac38aeb17a2461c414835910ba2aac29e936d08fa4d7437586f110aa2b342e68d47017a07b40db9436ab0f183c575885d155655b665f956caafb0b44ac5897aaaf7217443452d7a5ae430aabbcacd0f0a2b7aab6c53d2ad936d64058db5100955b64b5897d2a0955a6513897b14b51eae3d5913aaab70de46f34bf58e422fd206ec8e901b915be40a856ea6e34f5c9b8430d8df60c324b8c58f12e150462f494108d4720a435154d190525342951c0092545465e2d89196a98f0024a634bed8b6a2fb2961c713258521e643c8dfcaa8b1a04aa2541d8de250729e3c6f9278d4c4e1b69312aa5b14fca964cd5905a3352919c2e92465449e1de9126aa03220c9968dc49a831bc46a048fd8b6a23f2804c597201127e637e89f8a0c703b483149718a7a25c28cfc5ad233d2d2e1a98b4aa8232204a0846a39afa))) (q (ReplayFast.packedGroup 6 0x5e43908e9f15ae29bc5758a851a9a0fda7b0c57b018a4ff4044835d0e4e3d841b78015293205e653794b715ae2a645428ac115d605e4566457b818a4ff4044835d01de18bc316906923ae4ed416e8359104e1c846a38def0af6446a8ebc089018a0d74077862d0c5e41a4ac290c2a0d3209c3938b9b0af656a27b0c7271b25360e16f88231e5a003c0768d830c5e49cc01a805505ee3ae279ec68523ad3ae6a9a839a977f1a3426793550f8241a23d5c39f177d0d763d580c50112209c85282df10460d7475c8f3d273e2b5c5428ac114862bac51393b514b61bfc6a68fef02aa00443418f610392183c31f899b1332237c4858bc1016a080c436805703324fce1cf932aa58b2034401828d058d46b6224844725793d8634295551ead3cf6044882705be031485283931e5a38fc79e862d0c5e2bac56b8a991582003c566803518fe4a841208757212a56e43a84eb981121eac41380c5214a17041b888550e424ed416f8f2d1c7e56421aec82705be208c75c8359298e47240c5800f0d06534449d89c106b91eae3d580c50e4e022441392c515ae2a645608aeb276a2b3463f875705be2e6c1b78e451b26519c79e8e3f0af6005400791ad1ec203b417d8054a57b4fcc2f14f3d85be38fc72288231b06003a796c2eb1e792fd6413836315ea4d523d5c0c50e4e02245fa87ab1b2600547964fef8b4616c450a4f858b06161c8bf94d68727209c340957d0efa13946ff839326aa178a778c79f0d651eae17283631b161a0c342800f01da02643738055260618b47c240c58f563fbc0628ef1158229bca5b8ad7150a2b9452d8a43144e51546d94ef1811217040628fef0f56209ca6c8ae51de20dc442a872b0d02511a74fc37118bd364e1bc8c5e818b3fbc3d58089018a3a7c00a919b1b253a7e44a88272ab6364e5378e9f15ad03167f780c523ee2b046c9948ea3ef00548cdc72506de52626c9c7ab233603140778fef0c1e29bca5b8ad715322a145728a5b144e2b340aa833f05a2169c22e852d0cd6190c4cd89a3135624b44ab88af1b260c4c6ad840908161db403c847b074643928cdc7251f8503163d580ef0c1e022441385c106f2317c71a948f1c8a2b5c54c8ac115ca2b343358d05133626ac4ab80c51ab611cc2c489dd2a8d3fbe8fb919b0f5603bc0448827257a17042bd94252a2e0b741ac8feea84b02248fb88272b114af68cd9424a3ef466c44a80890f5603bc317862d104e0d8ca5580352a2e077495e857b10a5466e04487ab01de18bc316919b0af656845bc519ba3360224413835923ee1cac42a51f786b251846f7519b86c647dc04487ab01de18bc31695450b8215ec00a919b0e4a523aad4cba72b4330045e8519b806a07748cd832eaa8b0d8c8fb8089104e38d4a4751f78f56022441391f72a8a1f3295ec335065e208417382e907f20a4414c92bd001d551604487ab01de209c9aa81dd1c8a0b745d38e3f27a547de077862d0d021e148fb54ab86c6379a8fed1fd0bc51eaea5587ab27e914ee28d85f30a7547a655c8ad9143e465c51d4af585ca0fc48f447ab953252ac57a8da315ae2b345608ae50f562b7aaa0c5f516621e64a9dc1b50d69535e7df85e2a957022441382df1c8a30a44118e3f2b7e003ca3280ed1b062f3c3179303006a419c120909522260eec26386a70ea1313e0498c4ea94f13cc2384eb985ca3ae41b28f1f0c5a4c0aa50d5412a75519e41382e51b160d8c71f868f001e1b9c076809907e62f3ca20cc01066950ce2e088271d72024c6c5862d229a16226ccd5a128ed02260448aaa94a324ec1ca408995ae2a64560853d01120dac4198a5105be0ecc6cc858f159a303e33586f1181d48566ff80349b3302244198a51283e38dc1d9836b036206e490a872123823c54445881d295636642c095af01da1e443598465001d36660dc81b103ae55f43be8d99001e56dc01a521595320224a0f883314a238dc0dc836b05be0ecc17f921515d64e7c02b8ac10b1e336c4b98a03288148569fd9214a5af0ddc2e6408981122aaa82dc1b726e93cce2aa82d505a6416a6ccc4652866514a044d4a1011236649fe93b49cb73964575484585aa22821aec2fb073502264198a511b32022418dc2df0d1e090cae5934f0f7e00d4075839b294e444a044c83314a20b7c1ae881d2b4a360c7238d991066294416f94a106ba207442287cd2b4a02249508d8301da1a341fd80351fba0e5c28595451d860b1c404880702e2211c42480172996033c9c140899b06183c07682df01123ccc9ad80570635360e0768d832b72178a422c35d103a36644198a5105be51c4ad280ed108a391c12085e3098e489a422c83314a20b7ca508d9927fa0d7440e88452b4a396c1fd94570c1e2a6456b89891599396e4198a5105be36641ae881d2b4a03b41b7872710aa02242e648458d1a20744198a51001e21141f892d6908b2114950836f0d1a0b7c01a84cd1cb64dd498e8ec327ba1d441c58bd09cb7211401a80ed099a178c28592a10e4e0dbc34682df1cb6425417f874527ba201c1048b789cb7211401a80ed099a178c28592a10e4e3b0ca338807071608248c3484587e602545e8435d9b324ff4a50883314a20b7cad495cb2b9e5714076835d2b82208c01880891cb6019cae688412b862114a9f82c729ad573616f95cb06ba00c407680892b99) (q (ReplayFast.packedGroup 6 0x447c87f82df06de215c60683fb28ae36e462ac1b31ba130360188dd10cb20b04786465d8f063742221c65910190d76044838f11121c841ae84430c4a189c32e803518aa419c1458291181a20143c9922698ab33d407389c10f3e526c013853518aa303267ac2df1a560e748898287181929fe145880a8cbb022432e838e8c8f1df43408dfe88870d741c7808921fe110c323803307f6515c99d464781120e3c32385e70bd6374466992d48cbb1c844448e848c8f55f43be94a51909110e3908089111200c401780eb14fe213c22187d30bd619643cf8802888755f47fc8c8486bb0e3c3908089111220a4427864701120e3c444872106ba14cc2f385eb1ba21e7c40682651b4e2d8c221846a86bb02241c790ff06ba51cc41494572b350e3e044838f01de059c31286271f9e19745aeccf514dd1976044816706d6223407786270c4a183c89680151086466c32e868123d62d74935828b273a10bc0b48ffaa4d71a04214842702d20a341438ffb0e9d2d761fe87d116ba109a8f5c68116d20f142638787249544b6530837702d617248968725002d1fbe1bb816b0fdd44c6087842e994322341bb9582871f02241c7860f0bd232840448dd1071e17ac2ee860f0cba39a6340823b1ff61d4a650ca9915d62b5c5558ef727da2b945668cab226235da32ecad70a732b9437b8be2871f02242f4865d1cd21974044838f194220a42f38dd123d6005c29c51eb86ea1c9415f81b514c200541134b299ae22ca43594ca18cba02241c7888d1792005c2f38ca107ce14e629c836b108656aa650c0891ba217ac2f385e928ae4b5232ec38f011217a432e85e71ba20edca9f8ca107d60fa401a91eb0d1e49ca8f5ca9928c649acab24ca19ba254fc6f892728cbb02241c793fb0d0217ac6e88ffb0476518ca3b85e118ed0e3e04485e90cba0e3c4148ca11cd2207c40e85e71ba208ec9a1906707f6518c8f58b2713e14d0e40f881d2532441c76185e10ea532861c78829103a197404485e919424d0c00580ed28ae178c1fd85e70066134a9a1c0892677179c2f58dd125ab06e49a64ca1811232841fd939d25271e246e84ca1a7f6514a1c7c0890bd20e3c54c8aeb15ae4fb45728acd0ed63282939c00f0d1a133c2f3847113e227745738494a4d71d5c3d48ad71556480c5664e5785ca38fc796800f01da515c2f184cd26050e3e04485e724d619749398e5707f600cc6698dd10bd23cf4007868310460e3cad385e30e4a13946b84e57811217a4935939f1e7a4dec3348683001e03b42f184b115ae2aac5728adf15d64fac72b933b23c949ce0448dd124d617a4a2b8f3d2b36003c34195a70e4a35c4226944ca4d702242f486810bd637447fd947728c63cf42679457001d197604485e9006203ac32e881d103e178c2f38dd1220e13940998f5d1ae239a48f5d46304764626761839a9ae31adc13686b28cbb02242f4865d1ae239a656b935d24d535c60448ff90bce3744796823b17eb003c88990948cbb02242f4835d1ae22fd48c4865d270603ac01887250bce37440da8e688cbb03aca2b80a10cba050a8c4c08906ba35c49fd8ff908d646249c151d79ff203aca2b94ed001d462678e8dd09ff300bc018949297eb02241ae8d7117ea3fe49c1506983720c0a7fcc0eb00621c9442786630bce374466981b50142050c734c5e32832134c34186b69ae302242e48c69002e35c41b895629ae302242f494571eae546a634c3791c692fd6018802f0fa203ac34085eb1ba23fec11d94632a9d0d7607582e507e6030e7ee8dd081130d7406280c318d202249da4bbf93c6208c67b92d2811302240628bbf01870d740628bf50186545a5fac35d018a507c9fa496995ca2b346b88cbc86bb0314044835d01de18bc316882712d22fd4445857b1d920dac7228b851b0a15e401a8e6910420b8c00784cf13ba52542798b2c9cd338fc4f187c1057a003c0338e1b1cd24dfc148842c9ec32b946f2c76b15992fd6062835d1df225a45758e41159a2b5c96a8ae492d30d74a598089104e03141b58bf5252625a47fd86ad078e51d25fac089018a0d7407788270d02208c5fa82e31c8a0dac31688550af2003c26789dd29ca11943588b6922320c125fac36b104e317c9498ff912d1182615e83ed1bc90d76304835d276a0224062860906ba4fd45dfc82723810fde2e085828727209ca8d435d8c120314044835d07262efc1fb882709933cb400743f78c5e18b49c994648727022441393611e5a0fdc3c0951486bb18241c980c50112209c1ae862d0c5e3cb4264435d8726182404488271e5a0d721c9c0890c12209c79e839327f630a417683f70c5e18b40629393011218244138f3d07264fec61482ed07ee18bc31680c5076e00d412085df073118260628c69283e3be4a47457b86ea222c3938850899300d41f4824128ca003c34684cf16461d543ab87a915ae2b94566866b29090d7604491eb06ba031489f94af235a46221fbc60d01ce4d0c2f1435d818a0f9c1ae887905ca0d7c0448f1f2b321b9c413937b1eae064400781ed1c7e0a24147839d1bd210b4445951686bb0224062882706be2f5c04d83e70dce0b9478f8bf515ea469401a800f0992121c2f180e72822183427684f109ea146c4ee860911160b14393880c82f3209c049836528823c7a062c35d018a02249fe857b1ec2) (ReplayFast.packedGroup 6 0x30c243cc0bf08de1a1c3458689020e188c312848f05270a4c60088790dc50a4e14980350dc6003c6e9c28f06350a4ea8e82930636003a176c02f001e0bb46694db9a5ae21420f2c1e5006919563e282bd18e613bc32a952a9b3324ec1cd4d778a2a146436f4cf595ca1c0c5664b5189e62d4264ccaeb193221aa669d59f073932864348aea8ca70a3414486e08c9f193c329884e9933280c4d58c5595322b9456f8ba115992d7614782930dc1041e08380bf08de19fc345868916ba22345e5800f2b8238da5aec0bf08de1a1c62a8b5d1f79315608385e9017e11bc33f868b0d1200c4019800f01da515c2f183fb0a26143c36688250dc60c7480a8850977f2b945218dd315992b9e11d87830e9d041e05f8ae700662efc344868b0d0e003c07685e309ce041c3f8860d048e046484a410795ce2efc05f868b0d12003c07685e30a1e144c33f84e70d0e20840198031020e2cc41e190951c2a097c6fe83fb18621b3638f86cd249930c6371831d05f9305626687c716bd2efe5df82eb16ae02fa606c5130a1e33525fac23707352efe0838ae7017e2094a7b8823246a003a573c0bf08de1a1c5738b5d81da55646694b239d72418a43cc2990f9d041e08390a528ae14ee05f8fbd08df294405f4107817e041c29d945715ce21e4591846f2a2d2cb629d9516962712245894b2380661fc4412871707122c8c9c686b50d66061427882471d652c8e3e38e771d4612240074ae79f7a02fa43cc879017e041c29d94570fe24e34a8b88250e2e1ad43598a67087e13c4597800f076e382a43cc0bf020e14ec43c913f164521e629d8b231ff6039c87187470bc514ee43c847191022f2a11ec2eb26e5041e05f810710421a24345800f01da515c7ee8b30820f08f408380bf08de545c05f8033006220942f9847110460bac1768b2f15ce122464c853a88df38a4237913e847b041c11e913f2a2e02fc591d1d71ccd299e37286df052e1f3a3d2c8250e3e077c372423d8be6041c11e83c30f4911be2f983c3166217d458b823b1b3108f605f823d0d0e3ef42f98cd2847b02fc38f8107104a17d441182eb05da003c533823d166211142f086df08de1f3a11ec0bf0e3e209411e81df0dc21ea45728a7f159a2b7c336948494ff2b94566875915bd299e58b8d3a8ccf1b947c086de820f02fc412867f0e2e041c6c58f3d10460bb400793050dca1b7c95e925503be144c26787ce820f041c44a866694a30b7c5ab4667817e1c5c412885117160dc42e64107817e1c5c33f8825020e0e24019867f01de199a3e9c5130a1e1b7a333c5f3078651e46fd43898dc2145c3724107820e02fc38b867f104a17cc5989479104635c423593cf24a9041e05f871701df19fcaa040c391121c9c4e240bf8112030c41386230b7a02fc4468ec91f2e3e1205fc0890186188c0778389104e188c2de85872412222442981071f0a02fc3338533229a546a083c623241245fc2f188890b7a362ca19914d020e14cc333466595ae19765728d7715990e2606180890c4603bc2f4920908e619741c493a5276e2b5a1c4c0890186188c077920922fe178c07688271ba20e242f4865d153211cc7968e57001e46b459187550eae1ea456b8c31159919764138f3d0c4617a4904917f0bd6374473485e301da003c7ab843f1b1635c439295a68ca3419c53f83fa871f0b94614435d8a7a41e218dc2ed1829059e86e8226818702241c780c302ce19445ae40c381120e3c44480c305be38dc1d9836b05fe0d741f3865d0cca00544e0839b12761c9c18d466594c2328439380168cbb3d9c71b435d87662c54214816b13810c6e44483750cca42ea061c38f011243fc444835d181a030c16f8bbf06361f041498299072a0e7c3e986eb16590c6e1c7808921fe030c1ae8c0d11122efc32e82910516294418d86eb05be2bac533839f15ae2a6477b93ed159a4e0c1b88c0e8637572c18d85e70d1a2fd2528c4ef100a444c91390950042315232ec033092a02243d2839f14a21bac32e8b2d95d6299e54c8acd14ce2b7a528c0890fa7222474293828f4b0b7c695839501ce03b449d94ce8cbb09042f387a5165a553c076865c8f4b1e0470d847101ce4d1432ece7713ba003a061cc0d06ba0e3c04490ff111248143d282df177e030c32e83fb28ae179c2f5911314a24d3232ec7e901c200c424a87d30636179c4ee9113001e54fc6e840c381120e3c444835d181a2efc90287a5018614d4299803522260b7c075839b0bd6374449d823b19a6533a061c2df21fe222432e80c307f6515c67a88090bce17ac6e88c5584da4d32061c2df111200c406181330cce179c2f58dd10b922134669934d035a544a061c0eb05be030a32ec31b0bce19748898809294a56f41634bbf85be02244148e9521860d648e4937b03162efa3d2cc0d071e02244448a5d0f4a0fec01880eb18aa1f4c7fc831b001e179c6e891132a7d315616f92eb0a6a444c1cd920d04c637423d2c089071e222474282df181a0d7487f945719ea1e9462a80350a1a1efc7f98dd100e2526a3d2c2df09de201488994530f4a3fcc13694ce99eb0b1c12e82670729315601891d70fa530361c7808911121c9c4e28015181a1894313803505760dbc42b82250c9e0a5c4054c0d81120e3c4448727138a005460682bb06de31541134c0d81120e3c4448727138a)))) (q (q (ReplayFast.packedGroup 6 0x1db43b792811486412c51381551daa306c322528183ea0dbc7b1855d0aaa015c29f83052b5a2aca7b1c975173a25644cc84af1ec619128c7c3c9110221ea825ca9928c62e8c8c7904b1565463e57283ff002e290c67a94630a5a0dc45d18639018a463c8e1c99d12ea2a642ae85550c8a015c77b81452385463e34388251abe41c43d4874d099e4ea2825ca4319ea2b34572853f209614b42aa8d5912e225d45ce8ae9155625644cc88271ab63b546828473144e183c1fb504b95ca2b042fe8d5915d117f643f887b0bfa3faa5d1ca990b1a16a42d585a327ae2ba45138ac1104e0dc45d14f9986f241726eec36f20ba02fa65dc81905aa0b4c2ba904b1fd9251637b8ddc9253209465d44a394b62a14513833f02aa01f49fe8ae51f3224845378a11125233e44958931125a015c30b86191352238c48d899f128a02cc2ba959d255a10245878a43073e040c1b79297060a463c251849b033206dc3508acc98a70b7c17f911500de314a7ccd4b7124317bc08342778c7215a473f8d34847b015c11e80af1f32426a11ecab3020e01a4528823d2501074e0bb827704a2074c49082aca9271a043c28fc328a2145c36887d122fe5252a28c6810e9a1114a28917ea90b1a047fd86b9037206c47e2924aa5cf55ac97354758cfe388aa39cef720962aaa090c121023e0c4aa33c2511c0151963808acc9207074c03f8902a8c72a64a30c45d15993f965238a7914260b447f25457867e288a599c78316662012a2ac1b90d692c761688b1ca89b1c647ea4afb8b260d048b68afa9a9306d45b14afb8dea164c57d89eb186a2c6c4f989b913da2f041a08f7f1a9143ae3b38769117535162d48d44a0a728b41a78a129a932f048bb85930a7a22ec6a490eb102e120482954478362568a797c2ab038a3cbc2054c4392d6310c18854418cfe4c7a6a4c53d0b26411433a8677268a00ac6a454338e3e3372a12d3f7299d5066222848e9fcb29cc53e8b3b0cda3f92a08c91b0ae94996932890c936726cc68353fb8f26201a9dbc67f0e2a1b7a9dac2df05fd4e4e35392e6a6ff0db410f52d585a237cc5f78cc125aa22640e783e100fe0c629b0c18d03d54d760c281f2a69b19b438090e0a68b22ec45b88a125aa01fc7da53438d16278a99dc1b70d754c8698b8d8ea617097c1234f47836e0db417e448389063d1a3efc2a90ebe1f7a8d6c2dd23593a663d78e98a5af078474951ad811e46b296ac8c3113201fc8644f478c2e3d1a623c45d0e0e315c623819925a7015c83e52bd88b22312570cac915c22b1e3838ac695931c34564522b8cfe48aa712ce2516c5414e829830b0d8d412e30c904a95ef0d0457b5297a1ca22e41d08406a4fb0e8445c51f9888a47e2939c7170cfe199a935c6870e3e2cb2926c6fb0e0e2b0a886c6fb221940465438a9320222a3a91ad29f106d481690285e2a44f3b0c93e520d83e6087a902c50f088a47f2881c1b1220542fe0aa833f217d47ae26e863ca3972b743368acaa36706e476b51ad86ae0cca89fc1b30441377623e807d1b9a11d46ee8815103215243d886c7167644ee1ef8b44a25b14b48e550ff858206cc11350f9802e031a871c06d060943766648b4d252d42965b49068a12b0db493c5079941e20e2564c70315911aae35580e09d4f149c7534bcd8eb22f3441a4b138d122c4c01a4d7382c235ca832c1df1d25418e16f94050776097c1cd501582aa28727fcc68910453f3e17393729f03078496c4f6785ca3eea5a7c2e7169d3c362e38c689d6726ac5ef4e57822605c2726c16d1369382e3828ca280cb01942b34dfd80da0dc499085c706e22bf40708854883310648f84dfb86de538a4d9c9b320e1375661888190805374e59d89411e4127464e88c2a98e7166c37c8e4c986311f40e4834300fa46cc91e4b5185c62d5a596c7c921f1244e0f0836310f344e46ea46cd90fe213a32ac7d3088a199a327c0bf16a203822bcd2d313c514ee3e4875488df178c0868912863b274c6ca431b983a05c2176c66d22750a4e6ec8d94820f02fc083846f0d121a2c343829301d605041764293817e0a4c38d831b063a0ee64458b8c863b0c7418d8293214a02fc38d846f0d0e1a2c3448821020e0ee43168fbd006a0fc498543b98c6e391c00785150a16146407686e319a61fc40f082c720ca3b0c403431d863602fc149871b08de1a2408386230c4a481424787c503d21b8a18dc0bf05261c6c4128b8506360a4c05f871b08de1a1c3458821020e20947de80ed193200cc3e28e471d720c743718c011ba50c762bf857906390c6e05f82930e36041c444831b0caa481218dc0bf104a041c149871b0c9e222431286510a7600d418d828718e50a4e14980bf08de19fc3438107077218b401a83e916590ee605f8c31052611bc33f86870d161a240838e47001e545c63383b91c2a4252149c29310f211bc05f867f0d9a3ef243cc0bf08de3ef407686870d16208464c8eb9073e02fc237867f0d0e0efc43c4c9987f6334a618c1070c4a02fc23788211f7a03b401a8eb9017e11bc33f8687073e17a443cd39f274a3262149c0bf08de1a2c3448821020e209443c82930a2a003c01a863701da15fc2bc8eb9063b015417b8854852721e405f846f0cfe1a1c34586891042041c41282930066146400786e301da334c1fd81e1063a5704428889510ee) (q (ReplayFast.packedGroup 6 0x209438d8a451112337442785c31d962974514ce7114512a6e6ef8a9b150d39c69de946314863bdc56f8a6f159a396c38582d1269128a65248a4f14a628a452c8e710e161174a694e719ce22962684c45d159531ee1819405077614d496249a188ba1c2c44d41e985c24dca0aec7c325d5031e06381b10e3619fc5b182e127ed031e33f871b104a521cab288891a12031c60b835905ba244c4d08ea32456122c21f848903d2173400b86b3006a05743cf49a1aaca2224a4387eb1341031ea438c7b0916521c63d843f2aca19fc38d86b30eae21f4abe939f08e634240638f8306e245e263dc67f0e3620949db955518f5031eab28889104a1c6ca438d090b9a212c9b6887d001619fc6a886b318f6005c3ab879f0f221fac0359459245607ac0178e47014a031c0a291f91cfe2b0431f899917822bacabdd57b14dd377e54d8dde9a1319fc38d95b11f4a025c0134a17942e2a746848a72aacb19fca4388250e36337452e8c7b10a210fc63582ef16ad45e65758a5b15563bdc51391791b993bd677a8e7c98f719fc63d93b6aabb00cc1635273904a4edc3e19272a90f19fc8f1cb51001d29164448a449a73478c05a49a18f7a19fc38d86b3290e1f143e18fd52b62209421f8465006a1b9400b802703d6305c1ac82dd183a557469c89a1013605045e8555d811e55620aec08f02ba556603580c69a7334e42e655559b5e1fac7ea4fdb8e4e2e6a23dc1c908f61ec43644bf5827e160a159c5b9104e0acc5cd46418b12160c09f955885674c4c159449385d62fd2159c71f2aba212439286eb10fe2204aaa85b9104e00542f78dc710ee21cc6fd84930366523441082b317d6162430785151c9645fc31a874d005e092c138829d144e2b945428ac1159a2b7c0aa852d0eb21902159d5651b8e1c7c2dc955d109221dca4682cf104206cca548827002a124c6fd8c830dd62204aaa8073192200bc09f81f32576087423982b3144e2b945428ad715be52dc7ed8a5aaad7523401355658e4a559495d86011f1955962dc87250bde1c7c226955d10fe5554413860f1c961804439846d160e2b945608acd15ae289c56f8ebd0eb2266c4d591ee983316e44138c18aabb16e4413955b86de214a60ccc1917d5556604e800b0c0211b2aaac72710fa3afa84dc07d0b36426a66fc9dd19be52d2032c5c700c93f8655992411fc1553e6718aaaaa27544c3c68dc4928b26dc4bf892d0b3e2512aa6d0ad1565106e691841b1e3d55164a98c35215954fe2e186ccaa6b06e4013552b88ee11ec58855159fde16ac50d551390fe0f0643d83c11b8919ee33d896aa56f3b0c95b54e3904a1c7c42854cf80ae278aa57c6870e3e244a5bdcb7b0ab152ae54c8ef70ab15146410844a9e2f3c5c6fc4cd98cd633629f6cff900694e461798822a52f13d430351c18aae2a6e29f853d153545c65b4955d004d3fe60ef82b904493c865b49311004d363609e83fc9a073fe40074b21853e0f647b743f7959a3bdc54c946327da226a062ca8515ca01b402b8a4315be2c846c68acd1a060dc45608a8515ca01b452180c5104a1c5c4288895252e11341fb4d0395322b0473f936d15562b947908d03089a4e444cd4f2195ca1c445608a991cfe52ac5f14d8d80da4db477b8a9900ae1a4c33687590e0a518c44d4b2195562a145728a9914862ba4387834b1891236e01e810316411ac66c68cd8812f51440378021295e289c8e08a8529c63c848b88a5b067e533c181905b0362290c0088dc724a24a440868ac10b62055464184670d521abc358800f109e015444a80730166236c46f899b0c7e19143078e7f0a3a160c04b847324e22b5c5ad8eef0ca6201aa67cf2100de00847d8517180de0d64a674f21a9c647045429451295e289c03780230b1a170c2dc8ac102aa544c52d957306b2290c17f954d069200447f591131cfe2bac537863f1336268c46f88af016645c47905513aa9a170c560855118c616e42c691c1150a5144a578a27156639fc2a28d34a9c747045429451295e289c010855105ba43cc52d84672a9a320c55992510b1a318c2a2827715814706a2894af144e00842a8836b238239d457282dd21e6296c233954d19062acc928858d0b72318c2a28ac11cfe01f46818d2f0ae5514640e881f28de5144a6bc36b1ce9514641494511d59533e08c82fea95f3c34a28c017202f01bc1b885c702260342756ca85144e296c5218825104e2b5ca788aab102a3752483c1992aae2b5c37587210d5a2b9429682ab29662a645d1900d1d5a18f4322860f02aa289ca5785c11dce241c52d833d202d3ab6413872115ca0aac31c86eb133626744858d5f23a641c451387a914ee1704a28874d0b0616242888eaca01b18e45558e7f201952ce0dc8dc6a95f2b94413930f0b822a64682860f0b063b9c2c3847314b601cc19e9270a9570aac38886390cfe1c5c63586b303321d5c66589d513b6242c4cf91d31a0a289c74f8e7ea52f031433f955687ef07d41ff8639153252ac5218711002e14b45d192971a0a19143078155144e0dc48e18d5f12b241c425487a908e63a8c05f8e7f104e0fdaa55c7d515d2225c6ac8649294b14fc55952978e2214b454c863907fe266c4ce897312ae357c2aa84a920e214fc23987a915663a8c06252818bfa2b0443d887d15ca14b45d18a99231e2a14566946319ea) (ReplayFast.packedGroup 6 0x1c9c44a4d998a2a3e1268ac4f10acd34269ae822699f70d047704cf985ba49e20f2c091011a07940074cd3905615fc09f8666993335dc333813f26ad32463af8f7a98fb016c2ab4c7b873e41da605c1e906b205725f9c45d0e16169c2968bf317412fd64138d14978b0b741708c91260a2fd202ac5b906e2405c0368055019a0344440901c86370dc416e8d231e3e04cc18d49138e3e0b7497092f912252ece9308e7896bb209433f8ea3155b494c3724aa99602122c0f08719105619fc1c492d72466003c173898724623202544c3c90f1e221443d4a6189e20c0c9fb85650c0d2006413882914c205ac40087ef00623d72528ca5b15562a645138a8514de165467c4a199a7a344a50ac05700da27962ab8a98938f20a41b18e3492532f1441b42b59d86046434684f108820ad401347f588ce3b0c35c477997822e7442d853f20ee21a42aa825902061384451801f11a6271c5ce853f0aaa138442d894b08ba1de402e803d007625ac39c952c8007216c001803b2a5a3e8c27fc4ff09751f162b384690c151b06aa28c728d3f0aac37b852d00220554322899b133a242c4ab8d5f19e212b4360906e847b04fc0674055904e405c6fe930f09e2182a026c055158221940f4837106de0d6419d8055018e1c6c4128b850d3e183c5428a2714b601340aa859b00fa15a473f81eb05be08f452893730d0e1a2400795c117660094a0241eb94b629bc16889e4809b07ac34f860f10ca07a41b783590676031c38d8825170a110c5428acd14862aac0aa898b0b72160c5f58c7108e601cc2d88011016623744708bc112b224346cb84ab14de2b7c2268687009a159a34fc0c70e3620945c281eb150a2b340aa869f13322f044868d9714de291c56f469f8b6218fa0f5c1e906e2289a0f4c71b104a2e140638055125207a43e28ac103d63a7c54c87f5273e396c56f8a85159a2bac513946314de457c3368a03141226ac4b988af0d3e41648f8819900ae4f9452d49a1874649f23fac71b104a26820f5c7c512520154575871b104a2e1406381e903d51f163e281e90e3624a47c18055018e0b7c0838e7f0ad23a7c52392410b1a396c5758869140626ac4b987f518c6518c65747f595122ab450c8aaf20b2117433680570d3e066418047c5818e24a40f4871b104a3e0c2c68055170a1fd45548a8b14e22a5c5438e9f142a055431f8999178224343e28a4714bd2aa602a8ac10e3620945c280c71f0624a40f487f515d616345428aab1d3e289ca3181550c7e266c4cc897317821554486853f14de041c5594a6daaea29f23fac92915d615a4063892903d21c6c4128055170a2b0454c94631dee07ac6de810712de25cc9208ab3124e280c2ea886909621d5ca3f8e5a83d301545609195002a1c6c0f490ff1f0616e402a87f5252239fa3fac7f51f0616e48ca871b104a16344948b8515562bac5428a5b144e055469a863f1022266c4cc88df125a2f0485f8a1110da015c537839f27691fd60f49195002a3e0c2dc871b104a21442c6892900aa031c5c282dd1226078495f86870d12089485987f50dc64eac9028e7f15d62b045428a271566396c0aa8f1694d30f5469542778a8a09da0f4cf830b72465438d8825125201540638b8503d21a245ab82cf05be0b744f2d4b715822a1452d8aeb1556289c5378d4d1ba507a64f281e9001d29164f180490af128a616e83591c8e37048c38bd103ce532c0058e3c93433b2c2458a288ec31a2421f8c7c82bb057422190750b1a24a419d80c70ec24ff438d8e9f00aa20945c28a851582289c54c8ab30a7e52dc5218a6f18e2518c008855512ea25e45ce88ab12b2239445789991daa3c1c59092f302963a9a221c71b02ba3a7c0638825170a110c4d0924115d62a1454c8a271566169c29f8a45121a21a45378e5b148f1a1c5284a459532280c4b98a2ba8c615524d0c4430e3620945c2815d1d3e041c57589a114dd28a641286871c8a478a4d0ca8514b64994513415d80aa2b0455580c702ba041c02a8e7f0ec22a6c38d882500aa031c9b68a99148631c4a318dbd276225bc67d8eca8f8b2a346cb8a908ec30b7c43e83bf10f62fc49fb810d1b31057677b815c88870154560415d80aa031c38d8825170a05741b8892903d62baa0aec055018e1c6c4128b850b9a41d422184731d960572221d36d088607aea318a8514de4da4605890c80ab5404412871b1112297466e8055001a1a2463e84450ec21ef437081eb16ba1d523b0c8250e3629144448a5d19ba0154344884f0b86031c52d8a511ce1110e5128a4114b22a5c5548acb1a1200446e6870b1e9612aa0aeca291ce2291c8918a5880ab1c6c412888919ba29145c2815d00aa110c34591d08887209438d80c7111233745c28a45109e057402a885105f20bbc0dd93b904da110a144c39b072a04e4833415d891e4b34019815c80ab1c6c4128889109e170c66e8a5d148a3a140638b851d9607a463e8669104254043b082890f8a26846698c99027a003c02a805714862b3472d870b07ed26864e083031d8631ea144c6e303d60a2414a828f09de54223b0d501104a1c6c4448a5d19ba07a463e88210cd23b2c428833b109e170c2c68a451d0a031c5c28ddf073e0c0c02b8761248e52dc9de89a1074a2baa4d0ca730a7a3f923b0ca6514be28ac5368a69270a1d844d04ddf818e))) (q (q (ReplayFast.packedGroup 6 0xb143de871d100e197e34384e3a4221d32106c7bd0d0e1e0440384e30e99057e574815f1106083488f8a5b111e2a14575871d0cbe1d5c3be8783159a478c5018be50e0e500a32fc7bd0cbe201a3fdd4190a75083644788830ff60b043de8687041a009c273874c89df410454c420d8582447c52d8a8506822bac3de8687004613bc3a68941041a082488a4941a32a3752277c2c1053a2a1488f8a5b14de3904a5b82d1074a39e42778943037a24e479d8a6882bf057c16087bd0e3a43ec88f8a5b15d20b1454283410d0e25046ea86e110562aac8ca874d0eae1dfc57591d117ca280c8f1cdd1248221a28e8d04f23c543ee3c085351005250688f815f058a0b0438e820d04123714574829d14b62a141a081bd15d613bc53789410f0252224a0c7bd0d0e1d3440184e3222913be73c89411de9057e38e87bd15d22014277815f0efa2b34383877f15d61e0c3ab87bd0d0e1d548ca8ecb105648dc55592410b3a3292534c7bd0d0e37548ca875482bf1c743de880b0a6620143ab8e1b0efa2b343bf8aeb21f600d43c184ef223e296c34391e902be3754370882b2599057e0af870715d606f40ed8eff23a2037c5429403068227b44f589a917822c6c53451e98f7a1c744028e1b101614cc3ab851d0efa2b343bf8aeb21f600d40af87070f0613bc88f8a5b001a47441228a8501be500c1a089ed13e627ac4d48bc112b22c6c8f481bd14d329a465691e294d3203c40b886b06220e7c53451e99baa11cc91491e3a4a22a6287dc7070d0e077c87d8dd510562aac247859d088a20d45ac89ed04822f04abd51d1805e0914215c3b707d610aa8cad2372475447e41681e10e3a3eaa684c7270b8e447c00a8d09044945e638d882506ee2142714cf890b1524de5e784cd021a1f1c3438e2913b224dc58b86a69f571a1c7d54d378b4234da223c35906d6111a8afc3571e3d450e77f8754955320ac96b8aa903c22c045aa813d066a122c7794bdb8e0e549239cc7390ba90dce1b98bdaa1a3166431f50cf8a5a49721e0c3c1217f17fc3cc4e278e2222ac4ac8cf11c4e12aa83ac36b111a215a69ac6810f0a346635984f11fd12d0e2de86cc909717fc7664447953e29e4ac58a64818b0dac5d2404f877e0b7c85f84470012002c02780c500d20bfc867884b004a26f62368566920f00cc1fd40c5809e434485f907516861af449084470012220443f80c505be0efc8af89c100923ae468c89bd1046241c69a83fb0062387c8a693189a6b0efc06290bf10fe21f422389211686013c83a915f009200244e08d1905be1af44de88230cd2241c2b4835916f2430c17e820b173606642c68ab3159a318c67a94630a7e26b2483c2df0d7a26f4555890706b22de486182fd041617345cd49bd9052209c4de404f9242111c0058009217e21fc16f8d35009e34643c2868127863214359404f9a6a013c85f80c516861af41df82df20b6111c440804b05fe0d649c1404f877e0b7c69a8921088e002485f887f104e208c6148d19009e012c17f884b267134661df91430b012d0e16f8b43104e208c68c867f15ad34665a1882705be111c4118921001242fc43f80c5077e34648af89c100ce45e42c0868715ad45e60128606a2bf24842238009217e21fc16f83bf219e450e01280210c0d34668688447104e248485f888110fe0b7c1df80691a3216e415983f529a224ec1fd839b0066013c8a14b4396862aaa891c35905fd34d622383bf296634625a1d0bf10fe248473f8447018a0b7c1df907515822acc513854502aa166c8918a991a6a18fc52d899b06b225cc5a151238b3601a417f83591a6a296a868c44700120b7c1df8bd90096526c86750cb8a8a175a4decaab120f39fc54d935b1582296c69a8a26908301bc58b4447a17e21f4440887f018a0b7c1df8873124243444de8dc70c0637ec11d825f046e0bf4530800f06b2212442089070d76208c70f9075088e1a2495d8acd1cfe2b5c8f48ac115ca2aac3ac91ce937b50940c3825f001e26f408b90cb05fe1a0cad949bd801e01c401382ff219e13c442489bca17f448c49090bea2470efc43d84f51fca0b7c00490cb1d9a009c7eb804b24fd432e0108117219d42fe1df887b09ea3f9416f90d104c6371c0139425022e061c86740c585be0efc1b8910105fa0bfc083806b00c6407412f8027018a13d443d490785be03c475c83fb1a55031643e887f05be0efc1b882fd2202041c17f806b00c640740c380c5104e170400788230d06241c49d501d85be0efc80e4907904e4ddc82e800f1c7e523a062c87f15820dc41df9101020e2acc54c887d15ca0b7c55590bf11022a1443f8ac110fa0b7c1df837105fe018c0359101020e0bf40628a43162e434430384f1030e24ec00786830d661c5c48350bfa0b62b342968970a0eb2204542501da55244727f2c2df077e21ec5c487990f3604349fb81b10b013e0e3568f26938f271c8cd4f7b8ed637e2771d1d31dc63b527aec1550b6219127a5ce9f0636473410980169e2f004415849df90be277a186c9eb163607241a289f313721bf43628817062230d41864ee5973a3b944b54ea784d20b2a738c25d0441375638e90ca9b37366c36444039baa20542014e47914243aa5d6c727175938ae4428e2a8cf31e2491245478a8e19e44b54dd39ba6214a221c4431bbf0dbc0f44dd390aa) (ReplayFast.packedGroup 6 0x18a49ab8cd327d11d1ea358aa70b3e288a274c747144616342748fa88e8f1634274946a8db71ad435981b917a513a6415867f28ea354c27446d7a5da1d3485c84c100691b4613681ba8c9b35dc333451d8e32220a274cbc515910ae664a8a230b562a52109c213042d08665018ca0842f2094935868700e2088c5a884f525b61d1a109cec303bd083e2d48ae883bf0d9c28e806303be003c17092aa83bf01c405b8ffb03be09b435341df841e01c405b8ffb06ce077c36886db043e0afc35341df86ce1e9c107851d0d0e077c37082fd088a1224006868700e20d9c16f875513b2397c10c86d7057219320efc20f088a00340ef91b705be397a107c51d00c6088c03880b71ff6529c3438367041e1f1c27487a70dd2076c00784cb28a20bf2107c51d00c6088c03880b71ff6529c34383670f1613a43d386df0dd21c7c0ef81db041e084c0078c51006a558c4ee8161085e22442df8a9b042d1e9e40f82fc89d309b40d487a7001e13a4225478b8a3a018c1118071016e3feca53868706ce1d043c5881f08964a3417e478b8d0e0d9c3c582fd28a24ea23c5c687272119561f583948a3b0d9c03880b71ff6147210cd45f2489085e5728ae91532518c6ac40b7804600841e3806b267e1e9a038c367079201c46b980b70f162c5c3c6816514d201ac81583052ac20b7c171800f10e610bc21482b90432085c81286549ae70f244428bf102262ec2328c651106902de43980b698a3077c1078d7300692b1eab18c008f434c1486688ed180111c616e912a816f0d9c03887a1079211c416e81e125c24b949e094a9016e44e4420c219085d11c603883c906ce11c438c8b6510820b7c27a8f21004e0afc217842701820584a0d8c012a312106238871906ce0f2495882fc8f432084344868b2b1a3172238c07108e209b40db92ae88e30f241b3830500d613d401382bf044e0304217407187920d9c6288471044601c41b387a124c64f04a5d8dc510811e8611192da80e3088c1b387a105ba078497092e527824bfc3e9809915523ef403890cd0f8e4bdc5b247a190e611c41e4822306ce369473c871d0e322b1c2e8884b09ea1e8273cc82b10e60f24111836709ea4b6c18282ff2ac23c84410930502261b94104842e9b4b0f241b38c5185c6317417e806704da13d40134b0d944e0d1c52d4ac787920d9c5638ac905fa06a49829356959320ac17093050b112b1e41583c906ce027409e8131084a08645e282fc944329541a38a20940317442c348ed8282369232ac687006a195480048838cfe49e2420ce7f15d2289c52d8aab15320d1c03e8f9a8f432d94a0787a08447088c27a85628ffb22045dc442186ce209438f842117711f4e77e92e482b723b40ad465195922b1a2b1c3671cea2da4ab5422386ce0b841718563001e088c32887d308ce13cc7f98f2100da0bcc3fe47d389ea19442b182231aa21e747f983671e42009c036865f802a43fa328c56304460b8c170800f06ce325c3288d5116ca13d43d08f2104da01b432f87a08ca30d9c23384f316ca1e84790826d00da1ff22b1c2dd103e0d9c375871d0e3e1c643e9844d09e63e34441865116ca3c8403685630c822ba4a86880a8ca3210432848838e3213cc236871d0f3a43b450086510da601b400a95188fa713d43e946d78e321c743ce83670dae1b4410e82b921dd1f4e38c871d05c60b7416f82e106ce2da43e9879d16ca1e840078f21057e01b400a95190dae514444194bb09a9220e018941b084a109c443816e8fa72da438f86eb05c60b8440f83670eae1944037806d162e009c00a82bf2a32077c36b800f13ba514426580350ac2182c0b184250282160c3e98ae9101751ac41a47d3a48227b45e08ca08447194417982e100de2c5c036806906ce003c3fe82230fa51ff627987d3804e197e00a8c508447207c3438b2d004a13a4877844b0db6005411146518d0e197c3e9881f165a194427a87468fa70d9c76182fe8e8f0d9c931944928621e9c3de90ee8ca30d9c328465f8e321c741b392630d4e19469318dc68a3b498c353415f82be197c3ab877d0efe2b34575851d1c822c34672451d8cbe1df456687d302be2b04574865117b61c743de82c5101614743bf8aeb0f06386c3ab8ac113da27d45e0899f1bf22acc073921115d637e455985e32522183c9cb863c8ca3197c3bf875702be1df434387bd159a447c52d8ae9150a0d0467289ed17821e043e9871d0ca21d1c5758df915661d54120945307f600c46da46518cbe386c3bf8aeb0eae057c3be8acd223e296c5748a85068233944f68bc11bf22acc07387810fa61c743fe874728a619440a085e28e8f1a1c3de877f15d61e043ab8747269e220a672cac117b62ba2441cae9156648ec6fc8ecb140620ac5f293631071197e3de871d0fa6200c0af865e8fa71c743de868711061dfc3a7874d19ca3eac36f81db088a003c3e9802529ee3bfa3e9c71d11061dfc34387bd0e9a339436f87d31cf2057c01382c11e46201a73cc0230bea48ea672c68711061dfc3de874d02be1c74908880719ca008c40f8feb27ee045c10a954a9bab36a454c4ce591061dfc3de871d02be1a1c3a69211100e0b047e24a6980463facaa4488395d6057c44988830efa1e0c3ab8ae915822b345ed89ed178237e45598b9d25222a6467288689283518c9b4488382be)) (q (ReplayFast.packedGroup 6 0x99c3cb8dc7166208543bf8b8506b2013c6d78c0b101a196465f8a6e901b529454c46599b464ef440d893318a1111e1338bf1022e1e5c6e38b31042a1dfc6438ec30eae207c41288271cfe2a6c9b6804f1b320bfc54c8447193e2b5a20ec36f05fd099e13388271052209443e8215083a00942f9860109da2a6c8c7804f258a0dbc42b858d14de2b3454c8ad714b63a341689580883b21f47f5887a84cf21f443d8119109e10740138267101a19648f6441d90fa2144012925b09da10746d792c4842b21f4390878f1fd2346440e885110f60464133841d004e13c42768da7042a4b1268cc78f0e4221f468c4fe98f1e1c8443e880d1fd21e3c390887d101a2074427865924b647b27f4cc8d1fd1042616f83bf20fa0e6c025810920393fe60b5888f085d1826017860897bb0b741998bdd02622b2264ac4f51d863252164c2e5084a0b2412e839485930b94164828707293fce15e93309f8b19dc4b5817f0d8d3eae8c390e716f13c9e343912a955b2ab436f48ad915a35ca6dcc2e11b7137be1b68f2693af40c44eb8f5696cb4a5c43d49ef87a22d92425c84b1d8617f24e2c87f13891f3e4129433002a173444686578cfe0dbc0db944d044e09a47d5446f904e37bc42885bd1129085e1b581070cfe3a7c00a81b7289a35447fc821716c227bc272951d08de1f3a20dc5c117ea209c1b882dd1a46024c20d831b0cae161a7c1cf831ff53eae0db90189f53122ca2046d5801a1a149a3408b81161b5243ac67f036e51343cc88751e4d2f8e73f8be29f2b21fc2fe8f9507a21e626a1c72519b91fe61e48bf10f2e1fe48988dac971319fc6a1406380c60d5c17f4b719fca1e145c48b71023252127cad0bf10f5019e033800e8f371e6ca2a4f63991a4b127abc71120e13d2e1b885c923612f264408bc89cf7207440f946e977322345dc4db985be0b8c9f3924a9b330dc49604d258e4a0054a4c4c03885210bc14582c890f343543a8448f891e4b346014099a8222462024c8791de6078488f871d06aa4b8497281e907aa44e45748fbd0132022c0248aab144e0bfc1cf8d25002a4cba692c5a1150a436c1a68ac12a022bac9cf8e5b13fd21e60f0871d0d120d5416e887896930d84983490795d62b045598df91a4a40c23f6c889111a2b946198a848fd7494456042779566166c13b405f816602d401c805e8fd32b0454c80bf15662b5c7a58aab1cfe42b44c4897f159a266c390903115c91d0e43f8e948a7314e44c98ac08a730f24a0f8ab30c2218e42b4855111022e2456f85391792290c3a18ad70ce642b423e86ff13022f8c4dc8f15247a296a3a1c7171b722e2a29ccb89104a21ec56b878f0a711bce018890682731ef43bf877d0f821efc01a8ec30fd204cc09c87ed0fd61d0c3d483d5159a2b5c52d866b1b320cec73d833714de0b445d88a430de62d2273dc7c10e861efc01a81391d8653fa6ccc42f29fe0cda3f4cd9915ae1fa45664d9987e629ba3f4c66b0eae1ea43f487eb0fda0fbc5758a8514ba2ba48b086ef140626ac4db8be516da1b1441b9183033206f419d821e9b071d3c289875297031f1c5c044c985be13246cc868716ad132641382df0066090475c839507e20a647df84c906060bfc79688231b0606ec368868d0b72009473d810709a1360e01982df1e5a208c2c481bb0da21a346c1802509a239ea264c2df1d72209c0258e3f0991366616f8d9905fa0bfc49d8395073604e47ab80349b33366441382df06b2397c49d82430606208c346800f00960e5c7b18035229a23b27b1c03107f53d5e413804b0212270407885b90c5a1f3492c4d99904e0b7c71b83b306d624ec17f83950caa0e6c1f383e9006a012c08489c11f7e03c42dc8589126e3662771c35b17ad294688982f71a2928a61f8906a9397171c1b8806d0199268e0808f3086ff41c454242cb9486013c5378a270b4e20942a8863902ce0b2c1ac82dd06fe208c6be937329a21a243438a29148a27048fe8bd10ca700c401983f886ff2a1415581550b4e18e45598e7f1d1a18fc4cc89a3129622bc7d189cb06fe4ab2165cef71556013c31c8a5082cf15443ea8a850a5a168c0b383711d3e1bac38f87171486005c566946323862cf46af8ba11b2a2b7c3ab904a82cf168c29688250aa21f545428015144e35cc4cd8999133a26ac4b9890b12ae357c1658acd28c633d45d090591daa381c2aa8adf0aa6290c3ab926b2502066438f836f02cd0b2e4128a850faa1c5c33f8ee3148651341b781b70f36089c32982ca9dc70aac3888d950eae3b8a528ca51094639fa7a7c0bf20190fde5728acd15be1d641fb4f3b837a01cc5bc4f23933626644b98bc11d6b41048ef90769cf3041c02786049ce31db47b14e5f87360e5409c83fa96cb2d9443d4da595822a145728d738a5a3d72669c5f1017d32561cb9367021a009a635cdfd07760b7c7df88230bc60e6c3a5920498a32b5c5428a5b148636cc5374bd392fe25cc54d936d2382527a5e2c82905ba0d6488d802f027a07b48c3484d9a8e0b749f2884d223602f402493dd229e3d5c23386b6909b19fc63592770d691a8e2e0884d0b721c5c41391c90d5e1a8a564cc1d02dd2a9e29f85ab208215547b2805b00b2420254ac05705ee3d3c2ab4a69848654f2511cf951bf119d633a8eb4834f069c738949091071a24245878ba7d2) (ReplayFast.packedGroup 6 0x272c1b885c71a5204c4032930f014930fe036943696bb024c60c4b559fce271e3018ecc927b209438b8c3e8f4320948b946e790b625bc4b98927140617542eb907709b2036c1d58f0e811b02347de405586e2170402a86631a510ba6006848b16b905e641283650b823b9c582848d0dce0504174882102f11b9e373893c85d31704582848d1dce05040bc8b5505ce0ba43d04987878e109249ed3050afe261a385c45d0e16327249bc8270b8231a405f893d059624dc93580348fef0acc8004403817e21543758063124217943908adf15d62b5c5608ae50eb614b453b925c81c321542a480bf1bfa00540318adf15d62b5c56080e11b0a2b946df89d5136e100c4e38a43252217b49e381b92712296a201c2cb0e55038605f8dfd144e21544298549158216c40318aeb15be1bac542840305ba374c44a815514861c843fb834900222b34070816d2316159a2a4c5e5017d100e56b80bf0806207440f88271556152400b8ead202e171c2f28cb380da403a2a4c06315d62b7ca378f35159a2b042a486f11c9a5072201cadf15ae19cc05f855100c62bac6fe801519762b34378840305963f6c79a8c631966563a201cad7017e37f400a8cbb159a1bc45138adf0ce6154452d8a8500c62bac52195a70806318c42988891966380c7ef4cbb817e37f4513855115ae296c54280632336290cad384030e42318c42a4cb3817e37f400a8a270aa22b5c52d8a8514ee2b94659872123362154521840318c532ce56080bf1bfa289c2d88a5b150a0cfc0aa855115ae018c5758adf159a152452192b308060b7c6318aab02da3e144cc8cb2922f2a140aa8a430692018c5758adf159a0b741ac816d11ba00442d880b500ae53422a4c6bd159a368c05f87a900c60b2c6da89170b72171c55586f115be2bac5138a8506de152452d882905ba05b44da8cf7198d152656f806315d61af45668da30a91245e1b780630d7a02fc3d482cb1b6a2bac35e80bf09d62b34165872710aa209c55588291b462b7c5138a5b150a15266cb833f00fa166c56f87b50f6e2484501892d12fe32ec48b8b3b062a11d42a4913a9b6b1c9c1ba90bb11160b1468480331b6933de0de8fab19ee354a275c36f1bfa01b440f93cb09d60c027ccc8270b723f6a165cf990596406437580630bca2b049d289211f9621a45028d5f15be2b948968ad6a0330b2c7cc8f3500c640040318aab15824e9468ccadf1a322b92800c5b9104e3afc42a8fe986ea22527e5c06315d53e661658063104a1c7c7188d990b8600546ef8cdd06de22547cc822703664a427ccc2bf252135fe4108d7f1f793cd62f282ca9c63171c7cc493d8b82024449e4d03904a15ea5a8c0632a2d0b2e03180bf1bbe545a031c5ef1662018c1e782cb03660dbc9ba830505c64b6a165c5ef042a02fc2f48b5100c62b9454c82cb1581319e410865985c219625a8c0630be617a45988c6711020f34134836b146b10bc213813321a5018e1b88b310bde02fc1e78063104228d47de406396620f3c2f780bf104a0dc4718882316a243cc681941700c6170498293e90bba5142031c2150bde02fc5988d03079e018c08389211c79340e38b879a80c7209416e8ccf00c606b46814ea18b0e3ffc0644e79950a2b047508a429c7b2b7c5378ef714b60b445728cf5159a518c9a54da782ce2b026ccc8252211364e1b1905c97e72b9454c8adf1582289c5668bf3148536462458e389a33473c56b49219a324e7c49093bc9a9b0de4a714d418c8634bc4bd4d1995be217c55943c190fe0f025f4c29503e12cd65728aeb159a168c6c84b258e2e2b5a580c2a1257a3b52571cf07166a237255fc66b1f9526265718a83144a35cc55f498390b6433a0c9c1930ff21a044138215009e2dc44239493185235e42c1858910fb0b8c87a41938ff21e1441382150b7230a40c98c83009e52120c9c7170d02119c60c8051001e0b9c0c9809d0ea61d3c01794388ff3209c78187a50b7221541778c288f4b013c7e147958e4a364c3ca87a50d060054392919b06de33e23d2c7950ff21e923fdc0572ae51fe63ca8ad7104e1fe40ec800f05d230a40de821517921c946c98b43144e2b9456f86f71b4a2fa459247f98f2a209c5e487250f4a364c413821506c6005411292d90516078c919800e8f4b1c946c991f68f2b1e5415988270e4a2d0c73c47958cfe209c3928d93056608543ca8ea30f4a2c044c18fc32a3a162c3fc912f001d1fe66bd803114cd1e5615987250cfe122c0db8b608cb30b7417193051559111e25a92a684cf1a1c14887fb1161085643e87951532099c2238727042a21f41b583c90ff221ea2bcc333066238f400481ec888f1544133871b0e4e08544c48d19104e111c1ac82dd2392531c6708578888f346441389890aa2196422e804f04ce1c6c393887d296e35042de8a5b10a60cec5d18a4315ae29bc2238a269a83013ca5b89890aa2196422e82670e361c9c43e9515150a290c56b8a6f144e296c6a684469a33262432c82670e361c9c37585511556290c56b8a2727063cd4335882906b225548e489a924f5262632c93fd04ce1c6c43e8bf52a0239fc555898915ad26b633589ac997f30d492446418b061624320813f24ae159a5c2caab0a8a2aca40dca31195628e232cc2151599111e0088d4084cf111c1334095812a003a133c87d10a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c06417862b1e01417e36382810d8536161ab8ff4982f16ac7c9855505a60b544ba889912b242722ccc5b9104e305a2c8c8270b7236121c0c61113da27ac4fa8bc1186a267c4368259129616642a285730b2243444b585d7023e010445b83812611412e0cd8802961315142ce8b089fcf20ac7f34dcb8e3a42bc16290250d12372a812c71d03c21b8a80ecb5b18021b8a80cc35903d1403e16192508cf7223c5ad909f16b600d415e88048c9b0b4c33d408d90564d5c2c18091011a19320f2c48b091a20ac0f2441196d210448ae4e5d889a3972800cb9d061531be16e8c6e9fef3bf407a4fef80da171c74b90171112403a670c82905ba33840dd4cc59052222c0f482dd004a0f141619389198a06b4564911b1f4e29120b4c88f16d210a421381690586009a7f4c2d1068a1c2209bcfe9026e00227f4d4b9026e03c27f3c5b7091a160a7efc63d0c7e137c65a4f5f8f621f5c86b8f5e9f9f1c640cd4b058b7e2c127e3c71d058a4484403888f242110062008dec86e705ac44783729f7b0d8c5544fab826a306c97386b49f0717243664f538b46484a79ac5c320e53cbe6b98ec79c06267260dc6871d8d108e2fd86da82e33b5460d8ebc811f0d6416e8e310b8e3a5c0368c3f1fee005c066826b202e34a40478027084605c443f93ae9e130d6416e833116f204f49164ef586b20b7441281e71de93be616e88251f9e208c34493d49deb0cc45bc8ee7827a027a76fce4527a93aae3888d949c771c5c7e14e27a1e62d5a701c349002219fc4558e271d5630ca6ecc205095606f42398f089b7f17246204997833230ca088c55700ae0dc490d900f019a051408880730c8a54e44cb4b778e422dda6a9ccf92ae6351c6a1c68327a934ce3088d332159271e95b89c69a43171c42a47e59abe26e43f284971a411dbe40891928e07168c381845d0ede0aa470389d319953506381876f033e3b7a69dc53f1ab1036e8e68c0303ba3e22015c53f10b6175c2ea800301b600ac25d4b4d8e0e2f6c5a68e4e9a73016c5d54d258e0e451a3bccb9d0ef24102669c6890d164f72635c6cb2299313e7fd86da983b088c7ea4c0b827e4bb2601c5bf1dcd2f4e69c8556960316ac5804bcd867a3cba591cc6b020d2b8e02d8ae2928b0cfc4a24b1f902e2c7a2cdc59b1a81274637b89d08ca320cc3284a9b860e3bd23b0c00d0ec105766ef815c95171c045e647eda1e6532a2c7c5a90fd9084e6ef82128907163c2414a2985ce313a4f2cddf1815272e69d8b2e930f0b9451440f585ba457a071cef900c5003e071800e80a7014c007405180a2003a025c04b001d00de01b800e8017002c07a40f1801603c2050c00b0141002600480f0813b002404e409f8012027a34fc3490d3d1fb629f84591aad1b3e1b389868d5b154457285c3120e318a31bcfef2a2a2a2a29dc8151a0d09de6ec8cca81cb354cad240a98d0250a4072868101520b7ca37878728b204d47fd839304ee17ec54d94f084ef1a04054878701ca0e4ca2c813504332aac5608a5b150a09dc51340e58d0202a416f946f0f0e444c3c2813524823fec3be875729ae0dac71b8c1d05fe07ac02b888d2a36209c73f8bd3043102a67fd809701ca1e143be863705ba02a4a6d86ad112a350c29d88508d5b53641b78d250b9238d2054c78515d61e1c5b4836b0c6e0b7416780e50f0a04d492087891ff61df43ab80a90e4a1ab47c1830500ae043c601888d10d2281c4bb880d15822a647f7855681530dac920885110aa22344348a0312e616345b4836b15ca203456b8a5b1532155c02b9449060a290c0cc86f9039202a45138e9f1cfe4dc2054c92d12160d0c10180a9062918de0728785026a49043c3877d0eae1a04a37853b1f8e21542c6863716d20bfc02b8aeb10d2280c4b9880d13c918dea37942929b118ce3f68a268a770dac1ac94d881cb1e147fd877d103e20a473d8ec3022e039417f41eb885e272c21441359ff618cc6698633252603b43c48ffb0efa1a0429d88250e2e4a446a98e0303d6084c1b591b11a8e003c6be943f0b9a005c71d8637026a55620f5c78901da18cc41287170a761e143be9293112a350c49e8a5d03d518ce949878915d218cc948857c8c672c8c6df8ae88a771a0431984cf287e122c9aa86cf0a7518ce340882b104618cc8784ec7905a3b1c79f800e9e1f41747f48b8a9c0713343e39143071136fe3c28dbf0eae03b49cd886914062f948aa4dbf8efa2b9261cc53d0b2630e482740ed8f1203b4948810681db1e246e880ec9aab1c3c52140ed95d21df4076860f1ea533dea76922316bd2c8e3c28aea81db3fec07380ed023229a2076cffb01ce2ebc59787890f0a03b40078ec3022e2c8a076c4cd0bc604340768027097a003a65dc56520d24a4264ec5930a7a35548274069822e371c2f7806904be4072384c70924313116980931a80e30f24038887a9857207441083350322446a045c08b2235272e14592ce90030d144f989eb061a26e458d8c3524e248f40408815102e2c7c7858e0d118d1fbe33f871900e23f522c8c10121a10c6e111944c8617205c2c8847d0a7e25f44da950516fe15d461586c70c3a010418582811b3d0b8e00b831a847b209c1bb816b0fde08f440040a580da0dc42e38017202e34a44e5813100ca0154052905f05c611a47fa8c450601015602a8bf480cb) (q (ReplayFast.packedGroup 6 0x518c2aa855b0b56015c51383771f5912965728ba115320a4e2e18bf684ef2bac5428ae50f3a1c5c13b8acd0dd61c7c56f93a5002e0a445218d9714b6280c50289ab12fe357c5d08e4f1b2a2a6422684a5092e04dc0328aab170a1cfc51342778f3a1c5c9d2871f0dd609dc56c8add158a28ec5578a7d15723dec296829284ef2b943ce87170e3e1bac3d687af04ee2b020cfc01106920aac3368e0b1b2e116c22e8a03140a28244d588df1abe22bc8a38d951f9a067c25288a31172234c587814900bd09de00b892104ee29045198a37145a19b48948f7b145e281c594899f1ae6283213bd3a5002e248413b8ab11596472c541870b0a5a3aac54b89db1652267c4c44277802e1af413b8a7914ea19b43858f7b0a5a29c45018a071652255c4cf8a1320623af4242861512a109de155827710d12ca61b885c7202e32ca423c5b10d3d1e7657286a594ee2b5a230cbb30d4a159a210cef5299d0a4656f8ae514ee2b5c38b8acd0cda2bac3ad86eb1b2e4ec4501946313561a6c0cc83591df24f92125cae514ee2b5c4128acd15be19b4165806315d61bac9d2879d12422d442f292911582365c2968d89140a281c0cc8d5f133e332c73c8dfd078a0a741b58c25144e0bf413885b105c2092c1488e1085d32bac9cd8d2c83d716f441392090b1218ac19140fd8b72170400a88651242289c9f5951727ea21a438b867f140e267c6d280fd06ea49e40db8fd508424cfc87987a3222d03f62e08a270b1a2b9429689210b724fac4348a07133e19140a88ebd024628146af8a0312ae242c43293f52a2e19fc38b8a5b15be2a6417480fd14862d8455983430e22004464881990c262c0410340fd817e19fc38b8063165202fc38b80fd05d2321207ec5c10b1a02fc4908fbd1f2203f40f58a0312ae118207ec0fd0b7216f44328847011219fc38b8b298c9e35c49c6484790ca545a327c7171d3911862268f3683d716e42de808910ca17044368869073e1d5c0f593a517d61a8c33f91190d6507ae2dc81070b7a0224343864e81fb2acc2e08a2715ca16342dc85c10b7a3e447d8844d10ca49042968a9928c6203422c845d01fa183c230899b140619146d2886d10d205141af839f0eae4fac34086b90d66211c0f5446194861c4400885b9153214b42e0858d12e6242c4ab9041095a015c23982dd06b2210c5f5905506020664a118c3327a62a1422586a3078e2ca207ecebd133626644b98bc1129621b44348259073e175c2ea80fd086a1184820805717d53fbe02b8f8e9f632a6429f855512ea256479bca2714863cdc572464f8b7a16e4044864f18361fc47d593929f2316f456049dd8cb20222327c5b90b7a02243278c1b0916277232cc8270d0e208c8798659099e122c32794509f1f0e7c5f54ec98f7a1d3a75fc06723013a9e34988331cd61bbc0af8ad69d131a4ca304d4f8dfa277c6a74e4d879207ac17e4d438b521942635c7f503723ec42b382ff08ce43ca3fac3010fea0c12620c7dd0fce094413d8e009877186c30e88c688070d644148b670e5644442014beb85ba448a3edc7a90fb63a2437447f590421fd48794ac79b8e0f3c5634bd197da30ec9614bb38d0a350a563c6031b8e1e640dc893f06062afe41090f3137b119c35c493f9b8e06e430187990aca1ae4a6a8d428a3f184c28f863c8fa3076c0d346cb836a0882325c5bd1f2104de20d85bd104e04dc75f885319da0dbc2fb872b07ea1b2c245931e87eb16f441392090b1218ac0eed257064626f209bc1370c96482209bc87f0b7a209c5fb841b03ba2d9c5cd81370bee53641fa911309910fd62de8b6710fe209c5cd8bf72b4d04de0ee85bd1106209c5cd8b6710fe17ec5fb841b0bca192c2fb925117d611b409b856727aa49641fa952114de198e7648ae483bb16f420d801510923e3c325856724a2198c78081dd1df21caa0eec2dd291a541c0ee81d927c5198e2f285f7247616f4928887f1092209c5fb801524b200c40178c6b0cc61cac51384911bf606cc0068a6f03e6087414e8abf0fa23a9c49f8750957f296c9d28aeb150a0cfc5d94663891643cc9e1441b8b7a209c620837108364c3c03686630c9617dc90d8f8d2575106e2de8827188221fc7268abf18d23d2c00b841b29b20dc40498bd1239a194c563441b9e96209c2de8c69188221fc20d95a705be209c6144abf9d3e1bac2de8827188221fc55f8fef148e518c9d84fef957e041c74f86eb0b7a209c620887f1f4f2b947cbd24115d62b3456b94630cd6328a55fce9f0dd616f44138c4110fe2b94537939b1f2e1cac05f8a9901b6296c1688aeb159a2b5c559876b157d3e5e53785bd104e310443f8e9f1c9a2b9438f81791d932bac5428acd14b6290c71b9089237d15262a492409c9b22347644c6d8f6631b2207c299081d38de3b5916099c30cec4294a91951e2a4437b9010999f50cc36a8aac998b16f47cb4c058e3e301238dd187199e098477f4579959a2b7c52d83b90e363fbc7d388290af6222c1af860927b616342dc8ad7155611f46d186eb05ba028c1f78cc519c24f942bc81bd16f23c2404f93d48af311f47268c0681470b745558ad70dd60d7c414918717a215e40de81ed030a01cc71b8ff101462e12834c8890b86215a7f7ca5b0b8e20a41b293db10aa1c9c00b8fee8ae7151430e807b0ae50336ac6940b0199) (ReplayFast.packedGroup 6 0x11745d18c9a8caf0d6467691c90b7a066455591d316a6347a1fbc6571f2a0fda366c57508e6333a32bc82716850fde56f8acd15ca1544a3193d7174226bc4bb932685232b7c572806505222ef45558539159a1d640fe83f685231544375865720460a421fbd20315ad0a461488adf159a19b41fb80572781195e29c9023155516563398d1f1a0e2aac6628a5a84ef2b7c572819f8eb62484434406592422b9456f865710ca1d6c6508a0312fe09dc3708a99033e3bdc49087a900ca2b943ce86570d9a2aac41288550dbe11cc9078acd1e96289c03e85950ae921563708a990cae2b94490879d033e2aac33f920f15991b8613b806515ca1e7456f86570d9a20942e18b9b10aa290c37082d114de24bc33f868b0d1229445048acd27aa4cac501870503324e9a497c79d04ee1ea40328ae5033e2b7c32b86cd0dc2206455588250b8621541b88a270dbe11cc69f8a0312fe3732370c2770f5201943ce819f15be195c3668865104a170c42a8371144e2e6c5218aab060e24bc50189890a8a282436f86e108e606f439f90131261282633f8d97159926262f28ab2925f20942e1885506e2289c5cd8a43155624b439f81bd0dc219a42f28fe0913700cc9e746cd84ee296c032904c8caf09dc3ce806515d621fc0fe865714ba296a32bc30704ee2bac3ce882500ca21fc42886cd0b1a3e0c513953f033e2aac5728921150a013c1b78a6f1c7a290c5088e03125d190e4cf8d7284ef226c0cf879d104a2b940328a8515822aac29685971312195c5218a09141a289c0aa8a5d112a018c5598e7f04ee190c7638acc941b0d946904a098cae290c00b898911362a1452d8a091652289a504c33d15ca1c441558ac1033e2aac2cb852d02aa004403e89b10166018c4708aeb1abe4fac665465793122b040cf8ae50a5a226c542879d00ca1ea47188015144e05544c88a5b1362195c16549b195562e1473f859a932320947d98c0503c20d8c5d488210662099484949899582067c555859715ca14b43ce87a9153226240318ab31cfe40c44b8899b159a25fc6b08ea29313262444d819f0f3a545c7878895127a17324c4cac111362b7c0cf879d15ca01944908a431322018c4c495169323290c3888ef715562acc73f9031133226744a58d5f0baa1cdc73c49899556165c5428825112a3cbc49e8a269137067c3ce8ae500ca1ea449083ff11364db44c48adf15822a645218aab0f5e1eb44c8852d0e2214e433f8ea315d6561c2398d3f12aa266450184ad1a0a19144b980110c3240e4798499180ca1e740cf889b104a545c5c7829093131e74412806506ea42640cf889b26da3bdc5728adf2a2e2a649908aea9137067c3ce882515ca019444d83751556426457593eb0446243c1658906921f19fc7ea489b86d601943ce88250f52243c44d8ea308e62b94490909923622bac2c68ac1144e290c9f5852d0e2200442568d6312a925469ea82fe921f0ddc690489b944e290c630819f0f3a209457280650f5200445668adf158214b42d887fd06d62bac2ad86df0dc211cc0de84ad12aa254c0b68b1b059e0b7439fcaab2afe296a2adc8210d161a249ea9342833f067c1b580650f3a20945dd819f2132545c0cf80650ab60ddc62f455b80ca1e740cf88250ab60dac5dd455b80ca1e740cf81fd177a1a4c2b486bd15ca18dc56f8ac115d6289c54c87af0f5a14b469f8a03140a281c4b98d5f133e3414322812302a2230c45e89910c4214fc6c78f65089a22dc21092c683fb20943fe419f8f3a20945728065033e07f48d88c5f0b1a16f42ad8795150a2b045138f2f1485156e3ce819f03fa46c42de88950f4107f60cf80650f3a209442a85bd00ca1e74412819f17762b9454c8da72a2d067e032879d104a1ea46c8944115ca2b7c0fe8371144e0dbc521871112422bac9f58a850f5a1ebc0cf8acc83fb0dc456f833b0f3a209457280650f522d0c1ac836f150a289c560855b18ea2b340fe8bf28ab720943ca867f1d46290c3708473037a16c438880110a5a12b44878cf0894b1a2434593d4890b2f5c85992fa88431c441538773199507ae4d48b9d16f61a72032c06500c61bac5728adf0d4a1c7c38b8acd0eb219b40f5848510fe1d0c51385f915322034a3185ab06b20b74676889b0b7a1082242c1eb15be2b943528717159a19b43ac871f1486005c412806500c62acc3758ac10e162a642428a2704ee318ca0a8a85055622b213bc61104ed12162e39415165109de5728a43014e465c542888106be092e16e8bdd1c9a0fbc56441eb94b62b7c57286a50e2e2b3433687590e3e290c412806500c61bac125827715322034a318ba1135e26c44ad8911115e0a4420d85bd144e2fdc00885ab009e2a14255889b14de30cc4f0847300ae06641cf81eb26550a46490804f1c7909de2fc806484972b7c57286a50e2e2b3433687590e3e290c412806500c62acc3758ac10e162a640fe8e7f15562e142cb80a52ad225fc4cd903083fb1d642dc852d1486005c02a8a270c8200442d88473095a255c4ea80c51cf101963ce871704962b7c575879d0e2e2b343368277274a1c7c00b88250d7a1bac4908ae50522290c3d687af094a545c56089071b2e4ec46c4852d14062814503844d11be255c6af899f199601940ff81fd144e16c4242814b12a1129656684a5135e25dc1498a99101a))) (q (ReplayFast.packedGroup 6 0x2a141fb8a5b29e23ab403e87171c06260436643f787ee1c5c52e43f79052289c5218ef715562a642d58ad708fa0d6416e88432392446c0cc8073186630dc2ba42939dee2aac54c823d144e16ac3ea8063011e2b3408a8aeb052620a45c6835f0e2e2b5c05f847d24820b744218bc5223648b403993dd0aea2fac3d5897c85273bdc54c823d144e16ac0478acd14861c441488ad7104a1c5c5dc42919556296c03e847d039237347f88985102e24cc39f423d8faa018c0478acd022a005c2e4841b1d2a2e2c1258377047a214a125ca9915d602fc559924115562b5c23e8a5b27ae3bdc52187110faa2a14a6c82df06e2092c148892b173a2f0450a92e310d90a4640b833d03922c7c59c83df07ba231c61d87b11b35092e91e8cf31369045643f8b70811f1f54031808f15d621fc425408f8ed6092c3498291011e2a6408a824884c30b745ab41158faa106c2de9463153229bc43287d500c6290c3888a27002216ac8118a850cc60aac8b08ddb06922d9c50187a90e56242c4ab86871bb1023e3ea8693026e2aac52187110496023c412882915ae11f44b4408f8bca170c1488a6f0faa290c388876b10ca1a4c0318293150a198c8b08ddb16ce0d6416e8ced140628143d4872b1216357c343808f0c663aac51381990692004492885f705fa04543ed923b04c21d42148c6930522219452187110faa1cac1fb85e5026e2e142e1907516ce0294a7843f7820e3e5a1e0d20f15310a463ea8a4700c5092e4328e4124821794083419f842a544c03141258e9e1d4c28984d081fb3a349208a6f10fe2d5207dd3030729031601284f525890196083924080c7067c5028d5f140626ac56f8ae500ca166c07d8a4301fa2b343ac870500c62bac1258e5304ee0a4ca31406395be03f45668ae5033e280c4d58063174215c2031cadf15ca03f45668063156603ec521866d0eb22b0438580c481fb03ec521859b033e28146af8a03136e2b7c57280650e2203f42ca812515820f043fe837e824b03f42a8806515be067c50189b7140a357c2cd80fb14861654031890b15ca21fc1fb82911b7e1c5c5428125144e0d644cb91c88b2b2b943888aeb0eb6092c13b8bb90b2a2c9213bc27715c903f657280fb14861c442cd819f140a357c56f8065153203f4575875b04960a4c13bcccd1581092e5728ce7150903f654c85f9018903ee2cd86a305da03ec0318adf033e280c4db827701fa2aac5728fcb0eb62b044b9824b1a324c5c9b440fb95be067c50189b70d46166c17682770e4a03ec35642778e4a2b942e185c90b7a1f3c13b46ad95ca2acc351859b05da067c503899f158203f48188aaa81fb2b0457580fd12264fd2351c19f140626ac56f8ae500ca2b34165875915661a8c67a8ba115320acc09b8aeb13062b02351c2cb15be067c5728acd06de280c4db89ab04ee1c7ca7186a315d621fc07dc0fb01891a8e6cc8ae50eb221945d086ad1531166e0cf8a03136e2b7c5728825104e09de56b91e5155507f60129250833f067c0fe82770ae317e454c42ed86de38d2125cadf15ca2bac3ad8ac10e4a1fdc1b78e7b1556214468c88950446243a0cfcadf033e2b920fec27715be2b94062819f833e2baa062cac115322b7c572806500c607f456b8673018a092c52182b315562e1473f86f705d9092e56f8ad70ce6018c5608ae500ca1be41258aab170a39fc176c47d0b2e35aa125cad70ce62b94a098a8515ae1be40fa85c71582005c4d98a5b16ba3aec6918c831ffd031656f81fd15ae19cc0318ac115322b940328a270496290c1768aab18c6209c062857085db0194572806315be19cc513824b14862acc3608ac084970acc5558b851cfe44ca0fec06315662b0454c8adf15ca019441281fd0dd61c7c38b8acd0a5a1d6417688811d1e092c4ea87e1053a166a32bc07b00ee2c422cdc88106d60f2451a424b953222047478a27158225fc1b580c50496318c84d8a5a85db07f438f801714860194594859a83fb018c03281fd05da2e143fb8a431d3e166e32b8a2685db2a145608ae505da1fdc7188015155639fc513852d02aa166c52d836313222ea41468f8085db2b045728a4305da20945068a270ae315c45424657950a2b0457285718e220dfc24cc64313b50bb65218a8515822b94176804f1d3e52dc51392ad0c86251a176cab315822aac54289d7148509de56f82770d461b8407d8742824b013cac940fb95be03ec56b86730aa22b045728065291e403437b88270f2a290c3fe8a850cae26cc52d40fb95822b7c5728065124220941768acd0b4603ec3ca8e9f1486289c79787fd150903ee56085a30a5a15444068ab3155639fc29c9031150a266c4cc899d12e625fc4a58d5f264e336c2ea85d7089a116425a80fb0c9e1d5c66687e309324394092857085db0bb4560474395ca34fc57546e195be2b9469f8fca8d4709dc2a883c116a22b7c13b83c1159a19b4572875915822acc351855107821c7ca4746a38e16290a1e0c5510781195e5608a4315ca2a14171865687831bac38b80bf17c62b04406872514864fd456b8adf15ca24840278a6f176e296c1e08a850fd2195e4238a268783209c39286a3018909de2a88adf15ca019413b8fcb15d6203443f8291150a0fdc37586e107821c5c3928ad71486564c15588290e86195c51346e195ca2b3456f85511742) (q (ReplayFast.packedGroup 6 0x23c5608a270b62209c2b48a43150a064c10a8aeb04960c1c1398acd18e2518c04e808684e7023c5218ac1002216c4390809d11ba05c4039901906b20b7436a911a849701440478a43032608545758a27150a0d245608155153200442d8882714b6279456b80bf1566203492092b315c62f4c16f8059049630a456f867304e6113c22c8293178241ec83b82d30756236a149c999136a3d7424b923c84e719cc37f80110b6215547c9896f12f22e741698b7311ca266491e8bff029654aa125ca99159a518c63f866b0525064e5138a8506922b040aa8a99002216c44138ae500c61c4429680b103262b34a3191971daa25544ae895713522e744728911115e27546a08f0702e202d446b8cf118664ab41bf803904fe0674282845281630aac3888ac10b622bac34f88ad15ae1dac56687171e5d021e1a48155002216c446e8909128625544cc8f0702e202d40a584ab1daa18fc01c80870a02149c46a88d9117222f4853827f1a21027610a8aeb15322e745e0890d14de041c55990771fde4102028ca43144e00440478ac10b6216e4028809d279a4aec039860f01622a140aa817111be3aa211ecac118422b92058d2bb0c1e16e49e6809b011e2b042d888271d360d7c9ed888117762b940318aeb0a5a02c48d88687159a4dec3b5939b1ee902c60478ac115ca14b437580630c1e16c44138a430e5602a4340937b0c7a266c4ab8ed50806113431a8e4b0d7200cc2888878813b01442dc8a43144e00440478ac10b62209c239809d089a02c456b8c190dfe01cc255895d11ca05c4542835f27b62eec39584690d5e4e220b8c155069202ca058c0b100a10276028809d0163122c77980b11e4e018a058d01900a102762dc856700ae01445218a270022023c56085b1104e2b5c2cc83590dfe0b7404e8acd0e5608542c88aeb150a05541a480b511ba05b43e68ade813b16e4413835905ba290c56b86ff0b32320c2b384730022023c56085b10e42118449f87ff15ca018c2018aeb004e14b40548ab309ae12b435c895912ae06c44ce89d5178a446c75e8645084215fc30a861302a222e49ec8273161d01462dc8a271486296c1a180b100a211cc0b88ad7039202742b38c83176608f43908ef0847b290c56b86ff0022023c56085b115ca018c29680a9095a1ae44ae8199182105c605885b9011e2e2c8d880c700c6064c1b58894813b02c4234846700a211cc5218a2714b60d0c2dc8827011e446404e821526f22bac427888b018e025c56b849118321f1401392b30a2a2c8a04ed119089a16e45138011158216c45728711095625644ce8da506d631aa028c0b10b72023c5608a270b62209c52192bb0b12183c09f92570ace11340288ae50e2214b40b840518b72209c2c492bb027e495c2b38469013a0c8c0288a43144e296c1a1808f042a4de49398aeb109e2b5c44592b3012e444c65d87c4816316e441380b1047a4aec2c4813f24ae345211ec0b1148631c45668a2714b60d0c2dc8011011e2b042d8847309e2159c30085ed00ae2bac559823d15ca16445428155016a2384026832c847b14b46c08f7a816302c40eec5b9104e4aec2c4813f03b902c65218c71144e296c1a185b90022023c56085b1104e11cc11e8ae50a5a12b44a9895d12b22dcc472899d197a122c236856700ae02c403985870c1e3af211ec473148631c410a8aeb159a290c5138a5b0686023c2c8804d15ae32f495989b522262f042648d9715bd023e521808f15ca08544448aeb047a3cd42e18ad70dfe33b452d80a5144e0a4441385910a922ddc4298a85159a19ac2fb83f508e6192c65e8b4705ee26d453784c91cb2358a11ec08f15ca222411e8bfb1532023c572821515d602fc406924115ae08f44448a4319da296c125882717ea408c5bb8ce1144e2a145669463002216ac3358c9f15c60a4e60b87751e91092e0478ae5111208f46768a99017e20345218ad70dfe2aac9eb829108fa289c742872128c6343c65e423d9532023c5728889148616342de85c91dee289c11e8ad70dfe0a444148a5d06b21c848e48acd28c606644d6423d811e2794572408f847a196c04741159d4a193a047c24b047a22343ea8063011e2b3408a8681052606c417086b50d72212496582fd0aca1a0435c800d1df6139488793ae849708f43ea8063011e2b3434082930726092c08395a3017e4b9c71343938846494442481b918d61ae423393d484971f54031808f159a04549208a43047a223454282ab15d61a04388880d07261c5c41f88490496289c00883492a3629bca6c890d239245bc501424b95ae08f444687d500c6023c566811515d6106c1258aab27ae0b7423e911b00e615d44be8b9d178228547c7886c87272a64149823d111a1f54031808f159a04543408a4316ce1acc35a844d03320e4c20d8f4b04950e4e51386330b564c344844293847a223454287d500c6023c566811515d6290c3ab80a91ff64a4c41287171e96025c9208a27153216ac7019136847b08f42e18ced011e2b3411e85c317162b5c1498a430e220a440528a268523296c555859f0522205440c8c308527023c566823d0b861f5403181150526170c4138bf8847b08f42de8ced011e2b3411e85bd0faa018c08a8293a0462e2c3ea80630d020e4ca6c423d953208f451385ab0faa018c0478acd0d02290c5558ef70526) (ReplayFast.packedGroup 6 0x2b7c3ac91511cf206646d28a27237a4c4c1678b8526990cb65378a85159a2dc432493bd15be2acc1ac836514ee0cb433985af0e1a14fc93a8d3b1732343487089f30c2a0b5c16c87e5054654aa1b2cab3159a14b42d792c706964754674875d0ebe27b44f989eb1296357c7e987350e6e2b1c54c880d1a7623e42ed844f06bf0b5c06b43598c922acc2268d3b065b2b1c54c43238c2a4c9218ec67105c70b5c47c40f78a4a1eb4545403d9b4a289a01dc2e315be225c66b889705c62b7ca508b55101a2a645608ae90b4a0c745728acd0e02344c4f68b9d0aae03dc02b832d13d62c6c4f98d5f12962acc5428323007a016401d88f90d2a289c2eb866b05be0efc17f835706da18543098a5b177e40cc8cc40f781ee0efc766432d950a0cec1a682df077e0bfc513806b16c90c8ea508b55101a2b343808a991582169441b89ed13ee2e744578e831756015c191839f10f62d940868a69073e0df443283b105be41f45ec82530da20f5420593cb2b8d0c8e4068a99158216945d580570e0220dc4fb88af13da26a46ab83bf20fa21ec5b281990eae043458c8bd90ce20f5490e9004863b0b8c56f889716e10b8e44b8ae905c63f9456642e38e662b9434983bf13de21ec27a802704da098c88a810906762bfc7448ece8527228c45d88e9114210d40934291a48250d20c9c82d299a530c19940a58202040c05a40a3801a1a3c092409f836a4a42047c7c10e9e08d49a84087a482041c9cd404f809e3dea028ca99155625f44cc94731db647ec758863f00e601fc3738145142a032a027ceb3140501360478a4300a2021c513804d06d6013c5668c7101c22b5c33582911052028c4a98b73198e06f45bc91871e120fbc04f87ec8147290c0478051010e01340278c71144e038456b829105ba2b041b5819329ae0c1c566866b155611f42cb8c7315ca085444580a507722bac30480a30af23bf470d87bf082215845f54193959a2b5c3358aab0b2e2a6477b946302f207ac4be40e186d607a408a80b186d607a4031868715822b942968825159a2aac86f8aeb0ed6241c5ab951b21e64e6c26785ed24ba1ea44f8404f86d6289c02780c70cfe1c5c8d8806303261732027cad70dfe0a444148f152222018a026c087144e023c56080511556165c5218a8502aa013c02680b115ae1bfc6998291156620a41ac80bf2222018c0708721109a06e494840b1904a031c0588ae48327025c627404d811e013c5758087144e290c5668c7105260134572876b03250a4e0478051148631c40438a27150a2b040aa8aab0b2e2b5c69982911566430c48b426195562b5c23e8b73186a331c79d8574809f2a140438a27011e2b040288aab0b2e290c10a8ae500c6013c56691971cfe17bc77b811109461a1c130404f842a018c0478ae5009e2a140438a2700a22b045b886810f0a0a4c04b86db0c8620fc38b89311af23142149c21500c62b9471d811083272b0454284991cf102966c393db05222b5a043c087014a064a125d4772521064e54c8051010e296c053808f15822aac5218193150a0cf41498ae500c614b4088806504962b34a3189711566041c5378dbd12de25d45ce8b1b12b226648d18d5b0ada3412032cac115ca044477b8a9915d62254032893d16690a4e028808f158209ce4f2809c8327029c028808f1582045444591790139045677b8a9915562b0457280630a5a0a4c5758065166a1a0408887172b0e26646828e7f020e04d408a411183262a62043c051011e2b040438a99022209cc57282e3032509ce445827285c73bdc54c8aab15822b94031852d0d0e0a4c5758065166a1c5cac389991a0a39fc0838faa80cb019472042938a72038c5668971156509ce5558ac11e2a25044b78c3522f205e656b80bf2a9904460438a99014e01440478ac102222b940bc81939e9e2b5a0bcc08f1582029c043811100c601441b28aab0b2e290c0bc8aeb0326092e38b87a48327029c0438a850222018c521808f1582014455583650d0e2b94296871115322b34a3189711b7a2acc4ba81071abe256473c8f571ab61d5c3d484730e9e335445882dd12761c6c4f183292b1905e65608ae50a5a1c445428a9910ca22543d08acd28c61dac703831c822301440478ac12032027610a8aeb0faa2a64555859715ae02fc55990ad0ef225f2043c017011e2ca474b8829141a171c0288aab011e222ca0a8ae515d6021c38b8acd0ed637f448340879d2e222c4148a0d0e56171c1b2805580da31aa028c01700a2021c02a8a98810f01440478087013a04445fa8e9f0e422252088c08f00a2021c04e855106ee17048d880bf0c0902765218c71159a1544047808715d62b042d18051013a2b5c05f866b156620349208da912e60dc4501886d073e46aa04eca4318e21544047808728c64ec4560805102f21964406924108862cd2043c05128262a145218827011e15441718a5b067a2b0410a8ae50a5a018c2d185c1002e021c3fc871715ae02fc0e4880d009e04446a58c50810f023c10a80630aa22b042d19463010e15544ee880c810f0854572808f1582014456688270b8225d45ce89591332356c68284730c1e160a028c08f1582290c51385b100a22a64043809d042a038c4408ae500c62acc5b887110a5a2b34a318da9173e3b5204ec051011e181405f865913ca018a043c0511532)))) (q (q (ReplayFast.packedGroup 6 0xaa4359403d9066045c19d869307720bf441095a30eae04d43cc879f15be2bac572803d0bca351454c43b990663b0cad1867f0d061a140cd958d0d76289c278834d16d22a121c9c33b06fe444c7618b6924ce4c74ad1437f86760bfc18282dd036e0dde52d834514850dc67f582fd06060cec02b8c3d10710dae1b585ef26b10dae35583598f362cc216ad39f020e18e404f8aeb15d22a642d28adf06fa2e745e0886910da1d5c72d876705aa4a741ff83590d0a511a1acc10705d2224c1ac868327921fc42c04359985e56c49628c8d2b5d0ba638a819a85ab041c54c903702062aac2ae9475089a066c35d86b3036206e434193c90b010a8e0758b3e8543387c8eb42778a4a184c31e41f985ba3c9a0a8ca9915ca00643b68ae90e0220d44fa899f13da2e74349809f00762b041e494630a5a315c2ae8d570c8a03fc2a081ae828f518c8ec4123914a2654310401995ca027c01d8ac1024614b400c402d9056280200ccae915ca1c0441a89f31abe1f74196827b003227b44d48b19033227d44cf8b9d07fe191431e8151028e455c513802d161e248c156819d07920da4182806d142a3c1454c412395ca2ba4380883513da26a458c81990d3227d44cf89eb163627cc6af803b07fe2b040fc801d09ae115426e8ed123d619141969157024609ec79888c7005a248c156819d069e07dc450938914b60b5403a831483f32b945748701106a27b44d48b190d32027c01d8ac103f211440cc83c90436296c380883513d62c6c4f98d5f04ee0cec1b383691486289c86282d500ea0c540fb94f484ef06641e4821b14b61c041ff830500ae01b4513852d1882431403a8bec84370b749c341f995ca2ba4380883513da26a47b48698835f066402b830506ce0da452192ef144d027e01d83ff15d22b945608aeb013e1c043b58ce513da2e745e081af153232842d28a19200e1ac442e876f04ae557c2ab41af95d62b9404f876b007633944f98d5f15d21c0413b8ac1199616bc4f68bc113ea238c4d481af03f209ec57285af15d61dac38083ff26661a646618251089a11449878a27043629bc7be8e01069e0ba210dc1990b5e0ecc16f8c2506060cec1b3835300ae290c52d81ff17da02d403a8151218906be5758ae5013e1dac01d8ce513e6357c574870104ee2b04665827b0a5a16bc4f68bc113ea267c47189eb16360ffc555821b2666459c68688710c8a06bc8ab86191345086e5748ac10b5e2bac572809f03f3203c8b341af83322aac4098e4107660b7c612830306760d9c1a980571486296c39f807d03f1055e1cf8290828b0fa4a4a84c729f102b621a84ba813f2ba456085af15ca471c4f989590a5a1c3401d8891007a2bac9f58145089a12bc25489f5133e26e44f6894b173a2b3434087730eb61dc43ab83ff035e219c68686450a02048c08088b71176228c4af88c311e2055c00880ad1486157454c809f156606dc35a871915ae428423b854b113212ec2ed80d9075d027e340809f2b4506be572803b112200f457593eb028a11345608ae9238e27b45e085af0e1a06bc54c88b310d906be575803d27d62b045728ae9238e27b45e08291159a00ec44881450d5616bc4f989590a5a1c3422684af0d021d5c23381af00223f5452141af8076289c340836921e6313c1e38ff4828b2bac3b987710eae2b0457491c713ea267c4f98959115627b45e08b9d0a5a16bc3868acd0d022bac1ff8d0d0c8a051409181af10da0e7c08088bb1146253c478815705422a6438686b30d72066410d8a43002239b4256850116010a8656685511c1e1acc35c80111486086e10d8840835f183c3408aeb1022390492089cb05422a6494895a304d606bcaa142a182461c341ff855700ae03fc45188f102ae02b425683b3267e0c0c2808a4303322c04736403d95d62ba45728ac105422acc6fc803d14050a86566835905462bac5748ae515824fc438685af0a5a41246868681106a0cb435989f313ea066c7e78d5f133e1af4521827722ae1914150812323310d6609a93f0865b20d45ca87e6854711345758ae915ca0a8c501886910220cb46ac8a98865b2bac5728ae900760a8c501886926d61a046fc8ab3026a21c41cf8e4113aa119c2348b2f253237d41f5870d04ee00d43d4956725210a8e560803d97ca471a01dc03b15d62a145748ae515821c342d7883513da2f041518acd007a1d5c9f58681065a568c35c8291121a0e7c53782df14c10cb657587730eb61dc456085af0e1a20d44fa899f13e622ac6af852d150a06640db8a4306960aac1bf8201050234343228f5f024614148cc403d85462b345748ac10b5e00ec572870d106a27cc6af8e7913da2f045758df915663f3c542916114de0b7c0db803d06da46ec84a8d4705531a0cac6403d95d22b042d78ae50e1a20d44fa899f00790a8e5748ac10b5e00ec572870d106a27d44cf89f31abe27b45e0852d15d62a14349876b1c6e332c13b8e7923aa29bc15182a9065a518c1ac880f2666066416f91bd00790d665608ae90b5e00ec572916715d50cb63b5870d106a27cc4ac89ed135232dc254869923de1a8428186710f76068448089ce8077225c5748ae5158200ec196869317b627b44d483591532518c9dd8d3b06cb490c559435995822ba4572889700760cb45ed89f5133e27cc6af85af0e1a29bc2f789c71d1a) (q (ReplayFast.packedGroup 6 0x17a42f28aeb153216a401e8acd0ed62a64126866b01162ba4377883522ce4ccc4f689f3102239049b589a9173a2f0470389b9047644f42ab8871089a337c1cf810329fe4ba40ba93c8811701340eb84eb02ba2b9401e8acd03ae17bc575876b0bca2b04948824d009a022c52d81f5144e038456b866b0dda09241ff81dd155614b44e8847d0f661ec48048619118624741568ccb13aa274c4bf8bc1200e37320eec04d007a022c0ae81d7252217b42f280e1159a2b9456b86ed0cd6289c56082cb104e16e47c281dd0b6214b4307862d1f1a18f4248899b136e337a124ca2715822bac2a88a5b009a2a141248c631556209c1b78dd28493013420c8dfb14dd03860ae81d70bde1794026871f104a038444a8cdc81c300f4026815d03ae179438f87f719ea03820ebc15d15ca013401e8acd153202fc38f882503ae038c575808717723d4c56041d783ae013405f8ddd15320574572803d159a0a6c2f485bd15d6021c124429b904a2a64572804d158250cc44a81670b99075e02680bf0e3e37742c6810714de00f40ae82cb0d0e209454c8ae50116296c56689370b922aac560946319ea14b46de896f12ea2e7458d8d5f12b226646ad84730dca1b7c0de87a9022a191414d8a85080a2a6a0aec08b03ae057405f41d7809a4a440d2872709d6197a0d2c36f0099022e026803d06c620a40458727009202fc9488a0d0cbd022e0268363105200f4165808b0e3e02fc9488f3f01df06cc16e8301018f38fc9ea408b807a0134165882906c6022c2f792910bda179442881b305ba52f444a408b905201341b1803d017e041c6ee8687165a0784a71865b1cc21b94a0b848b16260ca45a485cc807b0694077803d009a022c0318681026a3f52045c04d06c6031c6a980be807b0a842f28a9903ae37440da81f501162ba40778aeb034a00f434982e90552113435d813515be0dac96342e981de075c1508dd1036a1e4c35d844d0bca2a6457481a5007a0aa664e8aab211e289c2d6883913da2e743fd855c8543075c0458ae901de069401e8ac1013e0aa41509291036a1aec2b2940685432bac54c85a51dc227b45e082a129920b560db839f29510a865e08b9d15322bac17282d510da0e7c15042d595d620449b585550d0245920ebc08b15d22bac0d2803d06b22b0404f8f1913da2e7416a88111c824dac17286810c8e075c01a83f301d6475ca76860f0bba3d9c9aa93972a3e2a645559369175630e4226805708e6112c8c042d5807a022c5758ae906b22b0478c89ed1782027c07781a510da0e7c1bf8a9905d20b94150c2d50c8e075c01a83f305410ba65608ae90b4a2bac537890d05ba2a141a98d4705fe015c174881d0cfe1a0c9f0437f81162bac1ac803d15d22b041548f1913da2f04436839f01de069494882dd07e90aa6045809f15822ba4575803d0f3e0aa42f88a0311522a621acca4301162ba4575803d0bd60d643ab81350f3e4e7c5728869178627a21acca4306b2022c9cd8a6f0bce37445748aeb034a00f41bf81b915ae4e2437e8a85074a24a21acc1a505ca179c6e880ef03720eec17e94050d760d5c88c421798922aaa077c08b01de1c5c38a837f013d022e0d2808b1afa03ba0d2c21701de0694575808b966217d40dc808a81df066c077804c834b085c1ac881d0d0a1a040d2804d017e018c94885ed0bca3c340da82c1002a08840f98033052e14dc9fd41a5842e2b5c01e8ae9034a1bec41b41a593d62c6c4f989b913da2f0401e821715ae0d643408adf10ca2ba49cf88210cd2296c349886910da1da43b3839f077237449488ac115320b5453782d1075225ac87588b71172150447f8abb045e07340c18311034a4d0437e87b51a0d0ee65e0886506b21a049cf886d073e0aa457486850d0620840128021077218341fac1b919761aea1dccb9d0bca2a640dc86bb0606113402b958d0aba0e4e2d68a2686d72ba45728be71a7d0d661ac821715ae0dac1c980bf00c64a4409a81b52b450e4e5728865007a2ba404f8b031ba227b40da8bc10552568a1b5cae510ca00f40268a4315d2027c4f48dd113da2f0415481b92b450d66432821715ae296c01e87d506b22ba4ad88dd125222b0454c85a51dc227b44f989eb173a2f0445589b916360aa461795a30d66290c0cc844d0dfa07241008d310aaa46d440a88191dd61b143639285062a140c094840086b301341dc80be842f19fc10b836b06fe00ec38a835907250ee694885f11a910dae026867f0e4a5504412837f2866031c44a42178cfe0dfc1b58393009a1c941788c1d042e04521b5c36b2aad0e4e574837f158219fc01e8aeb013e1c54ad8929115323b844f68b9d17820aa4359944d089a4da44c58c8486ff19fc6e885e90bca17ac0dc8aeb1532568c3ab81350f3e4e7c0318ae515d221a46168a0285e3340c02642e995822bac5748ee1175627b44088b9d1782458c2ae42a98eae04d49cf886883d32cbc1cd40ef8e4a066a045c36b0f321aea044c06327f100f619d803d259602240dc81b7166237440268a43013e2ba41a2834f05d20dfc1c98a5b144e3b0c17884f10d66207433f808a81134c741828ec32b4500f619d803d15d201343928e7b10a20bb432d8561011207a433f944d01de018c1098894807b045c419803d036206e40db8b31004e374452184f509e2027c1a782e9144e) (ReplayFast.packedGroup 6 0x22e032804d034a39ec6f34087809a1c94027887f042a34d40314065809a0dbc02680650e3e025c027808b010e02c4572408b90fe2142043caeb00a2021c566804f009a01946cc85bd07822aaa032c097009e027455585bd01162b9403281a510a5022e045804e813b025c027804d013a02c64448dae813b2b5c0288a99159a013c572806300ca027204bc051159a2a64027804d104e20945558ad7012e1c9c41f8ae500c6027604e884b15d502763b591fe812f2b344128ad70de2014405f882727ae3bdc555882914b6069454c804f009a025c06189c51f4d025e33586f108fa289c00a807d1b9a3fc463c897c80cb2b3456b86f100a202fc027887f1f2d0146027804d013a018c03280b100a2207441f80970d661ad423481b5249d014602785c3009a2e6c02780b1111a2a1443f8aeb00a2027403180fd15ca0134392871f159a04dc56b866b1556038c50180d513563f845138bdf059e01b40cc91ba81c70274572876b00c601344358e37073e29bc9bb82df1c7e4f5420e40d5813a013c0268725026e2aac2cf805115ca02c456686eb170a1c7c56b866b111a2a1450189fd128a098452d40b1809e170c026955b009e170c02681a510ae1c9404bc82515ae2b34335809d15ca1bdc4138aab08fa01445c2882914b6013c03180fd00ca170c02685fd15d61dac04b82d114de37ec928409d809e170c045c04d11120922032c051009e03f4045804d00a201943498cf5009e04dc5558b8506de2b5c33587570b86027452d8ced05ba21fc57580b104c2167c513806d24c64942058c9a713fa1a6c4358199073e4dd204ec0650cd611f43498757009e170c026809705a229bc0cf8dfb0d4d025e7c38919089a246c6e68afd144d022e02785c31b320132032cacd00ca018c04b8ffa80cb0134392804f034a41a2028c5e5009f0134560806500a22b9404e804f104a38c438f8d9320ba213c51387f714b60dd4542889502aa14b4058404f80a2018c5728ac1009a2b5c0278aab01162b3439280a90d021acc22686f71aba25644ce803d05d1022e0278ad7013a01440318ae5009a07d433586ed01aa437c0458aab08fa2b94560852d0b2e2a145598b851cfe041c8568d6b029a05544c087b30f6222d206ac05115ca013c555811515d5013e56b808b00a22b94560804d013a1fdc2968725159a19ac1598aeb0ed61bac41380630e6601940fa8ab324823dec02789831946358c4fe87b30f62116c228899913a6249c66580d507fe35cc5268dd281ab094462082ad123a257c46184bb01aa18542ec409d80a22b940328ac1009a07d454c8ddd15660274406837901c62b5c088882718d22b343768119174a518c54285a30a5a36a464f87031ce104660288ae501c62b5c032804d013a04444138c69159a1bb46ee8f9682230444071c04d013a0de4032905c813b289c07188250139038e51380e302232b04028811115c9038e413809d95822a642d3805115ca01940268d9906de2e6c17680bf0dd6518c4068f970aaa2e945ce89991b490146032804d21761c9c0718ddd00a23f6c5b38827043101460718065009a1c9c6ee880d156608541b78a9921762a1457587d51582029c5b38e9f14b64db473f809d0ef22434028409d940625cc0538065009a038c1b78ac1128246c404e40e38116038c0458157042a013403290bb06f2374c2b384f10c160464aa5415780da038e026872700ca42ec7cc8b67043102c62f789b080cb02c402680e30e3e209403285c7002a16e41b78ddf00c649ac7c0808b043102c602680e30e3e01942dc82f100c61a1c60e8cf50161038e03285c7002a0134071837502ae222c1628bad1b6a0a5c684415781c601942a88c630b8e00540268ae500c6437c57581572336059a0abc0e300ca018c86f8aeb15ca01341ba855118c6055c0b3c1151599055e3928d52822b1dac0458906820f2b045598e7f215a34bc11e40e3958201942e38a27150a055456b855118c61634699829080cb019407180a70b820452071c0651532163402685cd104e041c5e480e311022b344068bcb15ae327c3ab918e820f17344138015009a01941ba8a99010e041c3928de70af6018c5a594990426243a083caeb15820134566857b1ea62b92032ca990b1a2b040268a8502ae0dbc4cd899912e62f0403285cd02ce2bac4868a6f05be041c7918ab282cf01343ca9463042a2b9454c81670aaa02fc406406582ae266c4bf8973009a0dbc54c858d1582029c2e08aab04e6022c0bc8065264e353443a94628523022c55941578b1a2b040ab8301144e0a442e6430185ba013405385c104e6018c57294af0221055e5608157014e1704555808b156640c41398ae482af16345138015011601341b78a9915822acc4068da5042a1c9c4f2808715ae52645668da90de219ac4b991ab1406055a148c82715322b04026891305ba2b5c05f8ab3101a369410a872706020e7c1488a0312e636a454a957315990c06026836f181e416c56642e9958240c4559411595820454178809c859716d45c842a9a972162a150cff91d86143214dca930ed62a32124c72706de215a0eec6871d91075e21b843882eb221c748415d857a223c0b58ff9085a3b0c97a415185ba47348468f1e81c300f45668ad70cd6022c57480e11582027c2f78a990b4a0542070cad703ea2b940458ae91ba2))) (q (q (ReplayFast.packedGroup 6 0x539a084ce9105be17bc6e3823b2572042420b806918b9049686f8c970dd604945704499890e378224bd46515c9049634087851e061acc23484670bde049412f8dc688df2b3456f8aff15c911863008dc70bde0f0c9518492814718046e385ef0472028a22ac1f32a621f043a74445875646444ff4443998222da21cc44508711076342867f083910e624394e4886f0b7c82143d1822e0f4417f41d1918e24140e842919032204c5b98c3505210d267e484690ac5056e77f87510da6422a059c0b3118603fc0ad417182aa0d240b892df01690b9e116822b088d0846173821088473bcc9e9911a884301b46e3887708211076341940b1855106e3408c4e88330b843458822882b0b746c2441186da4c42202c6870f8e1d52138c2711b8d100ea2595328803371c1618a3487ef01b41b681b70fe90fd696291ed2aba14da18cc07306310d8e234836284d309a436543c180da0d5c2dd8c6a87731c8c1aa8d52876f54d49c44391914230ea166c06f17660b34013438b989a2d6c903803484a7102c12983b086ff00340dd437982aa0d348308d6486eb1a3c3a9436f8d061a14ac6436b905a4b5a1b1c7910d750d660d4806286531bac89f8e6a86034a7c41a42f1a53e349a176cae9159a2e5c56b42e9848633aa169cef304d606b40d983572b1a502caa5911a85671da43b388b6854706c47e0414d82a605347884291aaa215d2139c239004d099e40f94eb00da3454934426380fa0d0c18b42618b522a32125ce5910d1084619a8ee70661082e2ce847d2a06200441d418fa1e60b743748d91031e0844105830480332b5c566866b0031092637e8ad082c3058404880ca8317062cac68683037508f6a458aa4843f087c51889e91549087e8278837145e1c3c54942198a7e16945d5421586b62aa2109c6291805083e4178361145107ae35b86bb10421a14341879f00ce0c0a060c1b706ce0b143918d47044e087c0ee933f2952476c00a80c1184507761b38723036e0b141138d47078e2d8c341931d2b1a00520dac6831af106be1698844834b194c1fc829904cd067e16e81e125ca0d54970913919a60bfa0cdc59d0b522a1a06fc243047603a406f84c5004d05e6017803101f6397a0b3c3c910f5055e35b843f16c1051603e8315062e2064096897a8273165c6994137801e009a08cc707107504560db80e282231f0c3e94107a37a03f60d9925081c70b741e4938681c31df40ee40b19e061e6c3c286b325e2371c27240a98d0e122c374858318161622047c68725da1ba2045d46303d50196753870115c901463409454809f022c0278065015202c42f892910bda023c02840d585ba4492047c6870f7a1d3c0478edd296a2da486a93d5265501460589291049a17b401e8acd009a2ba403280a91d4e022c0278a6f15ae066c06a8a4300a2296c16e83532712554c0d692e727a901460268ae905a20d140e4928500a224a45cb8dbb07c20f8c3ba83a90a06231206ac2c316d20d9c0d9821b297e52b490640c3a1e6158a058c03d159a0134574806501523a9c0278a6f153202c441a89ed13522e745e0886910da1dd41cf83a928c601345748d570aba15040d78552817f0da47fc40b19532013410740a9807a2b34432804d01522ba2045c065009a2ba44328757026a2b344348a0317ca022c054cae5013e459c04ec5e51fa1022e09a8acd009a2ba470d8ea70bd617c4a87404f85be013a028c04d15d234b46938ea715c9013e02780510d1a1a3c3a293c923110146027805107d23252028c04f192a01440278135159a1d5c0328865009a2ba41f58035099a022c4ec875507160e442f180c325224e5c75388a71941022e26683eb009e04d4566804d10ca04e491187c7013e178c56b8dd1279219ac0714051809e04d4566804d15d2090c0288b5f0f52022c01a92a1182a2b9456b866b013a0f9c52d8bd501c2290a04ecc95009d022e1f594fa80a31d04266945d1ced013e02782eb0d1e516c887814507d65002027c04f15320194432804d15d202a4560809f0b4a00f45668ea71a2627b40288821059e272c6ff902926aa3bda028c04f10ca02a40268ae900ca2a64560809f007a2b347538d1313da2f04436839f0b4a0a8c95080510e9a1d44334868d04824f2401a85e3072e2f3c28584151dee33ca028c4cd00a24852032c8651c824dac92080650162027404b8b2f0116443c054c0a91ba102764328e4126d601940589241013a203c05f804d15d2386c5728ec31be20f9c1f48a5b006a133460a8b5f15ae03843d480d4817f3b0c432924126d604d472080650162386c04e880f017e0b7c6e880e395ca01345748025296a4d9ca7e87a907d2296c01a87c701c22b5c06acbd51485030e09a86a704760e6a05fcb2f27920e6c13186a6816317ac92040a9876a550a04ec62707d6475a04bc68d099e51dc6e8406580ca2a64432924126d620440268ae91582027c2d2803d159a3a9c043408b898e01441db8027028a0a8c7169542810f518c6ab406590ca49049b58e41009a013c0329445013d019643285e52481018e1b38c24809f013c34785ed25220edcaa140518d1a1a3c9e488210e96131c1db839a809f013c0a2824b098e13341db82a30069013e59784cf04950136027804d00a20194392808701160dbc444888d08de018c3408e7b14d602a45cd8f4b0f9d) (ReplayFast.packedGroup 6 0x13456943fb8d0e45321cec3ed17690dd624f905e86131dd43248a231332136431e40419d0215140208f13123224942eb42b5a7aa50bc2b34299839a37cc6dd85030f7109b63838518826b19bc338934481db19ac2a28b090b3a11f44b5830881bf01345078a5728ae2a0204ec53f1aad00f601e939e812f1d3c06f874c80c301848c0404fa2161ee201ed241273600f40758097165e4f24121868f009e1d5460983d7164e133499e930307f5013e9cd803d012e4f2412185e106ea013409a939b007a03ac95087a9012e4f245978aeb1d861a9c6f8826d0192013c833857b05d22a140de81e714860d2c1764097809a4e6c01e80eb01ce203c0768acd01922bac032809d106a27b44d482b50f524a84572809f012e1dac14c869915ae11343e48b12856b1a34a5a95ba85331d5c267868d101e27cc32f89b9004e1b0c2798f44813b01349cd803d01d60a64a5a92a10192027404f4299809a133c346939b007a03ac07380271ba24a4427884f526a62bb422592a1091610e201ed39b05be013434a82990192133c01e8acd00ca2ebc307868d27362044407839d072e3f747dd8241056a3b0c6e8939726aa112c3a6809f155611cc3d487bd1ad62b5a34ac2990192133c01e8acd00ca2ebc346939b1022488c0a0875513ce09049cb8a99006a39746ab4299a7362cbc14c839b0476374456092911022032401e8a99159a1694032851988ba355a14cc04d05324e6c575804f0776444c7618dd109da4d4c449809f0d0e412a14cd39b165e0a64263874922260e6a14cc5e3009a4e6c59782991022146467b8dd12522488c1ce824126aa2ba4579951f2302015c575804f15322a145d5958d0cc70d3451342999fba0a64a15465f901e27b44f989a913721a642268cde81db03ac07384cf0d1a03b47349495004e12f401a40d78b5a15542ab805b2009011602284b70966035a119c3bb046653fa32dcac117b603220fbc39f0332086a0e9c1f703a50bce80a8a78818f0bcc0634659a7d221f49ab42e78e7a0b9c39d44a9904212a20c3c1872615193e27a84e70ea115ee347857a8c970b9471f8f2d27a519265e08df88c8f444c629438d871a46022a6c2e51e4d0de670b802681930134574400787fe18e44fa88e313d62c6c4f68a430ba60b448d18eb712d614fc2a2854d170a203444e800711aa234c00b85af019200440aa83790746017a064c073144e021403685bb0192046c72b45139bea1d4c3a78e5f0a2603ea321c7af2ad918ee16e8335233a446a319d1451175101e3be86810e9e1d34908932887af1a3c8d4428f97661aa4a74424f8d0a19fc40e836f28160d5c147414d85a20f5c4f689eb13ee24e458d88af23460e141c38409080e093c01f814c840f1c3c103412389f2048a310d0051aad182634189bc8c0b20ac34381e117023bf48b590c11de6026c97692fc855b095415645fda422201a2f8c2df185117be1d982df06060bfc1b381ba85531a3c346874b0a22143c15494fe8bcb1da412b89fe8bb31d9c69345cd8ed20e9c4ff45c9825a230a2e3c2dd06a620bc07a8bb5084a026c56445c3879238aa2e0c35305ba0cc22dec3410b6601e458e883c88c3180c23045b9829201e405742b1a62a160a094c129025a3e7a009c8c300260ac22d8c5c506ae015209bc5b518c9037e120823b01be00d42609239026d109e1628367084d16ae3ba88b88b4f270497d45a3910e0f2c0b3826d190d167e2d9883913ea238c052892882630d4c16e8efd084a2b24098802f18de0cbc41681848b3701b492883c5082116660b585c50bee34a45b494df002d165e00b8d008b2b3e246014591858a3fe22c4c3df161d15fe4f58c3513e6357c78591571b863f62189c081062604b47cd457b85d6065a2bcc7bd100d04ce1628427176244840998b5a8ae302ac158430d8df6347a0a5c14b061915b64f6894b1782217c6fc87390701154e87980e483a319ac603905f03a115262288698863f0c7c8294539839e0f74188452b93ee22bc4f58b1b07be048420445278ee646d44354525869e3b62164c16b06ae0ecc1f38429111e0b2228fc1b71faa1adc2799119289114361b7931c89d7149c31d89a10811137630890d0803b007428f8ed10eda14ac196863d0c8a09ec30a81551bad13261a985350a663bf40b444af8dde452c8368cd8895706f47f844a98d161a24ac69342852f1d3c905880883e300d42998629129907be0f781f117d20a5c73b42db91a2231a06bc0d705b5128e22691d8821f043c0b942e983b20ba2220d11712910a3eab9911a83db0a3c9b04185830a07b210fcaf9043d105e34184410d650b861709168861b230c159417180222c847458170861302644da8309180d0bbe5ff8fec82eb1bf4186883a82df48a43eb8cac824b3a4443983c9024a05d486f8c970146371c563816f04be08d407181f3051a0054a8c8a0b15d22b045728a27159a006452182f90a5a1a5c165428d86d2438a0b7c3c91b8e17bc86f8175192e05bc41090f30e9e1d4c55b84410a2600d49ce94ad051a0bcc1778567084a434c2dd8e7f1eb505be1e486011b8e180c051817521be325c9c08563082e05bc5b593c103320be65748ad7144e290c52d81c9258505be9ea868d0e9e1d4c55b851302de00d4a56828d05f2109220bc0a31d22325c20b8c5d27aa1a343a78753273a)) (q (ReplayFast.packedGroup 6 0x8421a5ca850696290a108c0c9104e0b7419d8feb082a0bfc17e806f004e06cc18f41d983b208421e7c75d01e10a2e1e79570843b07648d28335043a04f414583f8904f204c0644825879e1042409ca850682296a356c3bf22010cf619e8af90d5904b6096917a8dff079c10845898c2a2c3a250c3dd0b11080e0e486ff247a4cdc1018201093e12841528cb50c891e0e391933a897b003401984bd048d09a603786d30e3235442348467004e4f540ed82688cc320ac64c8582885f179c1a18b6905861e0c330842e902343cc95593d4901b2084347868d12a120062638752869306dc55f8348812f025c58a47ff87661f1c85c933d006a03ac69547fd81ce1fdc73287308ff73f1c67f47f99f8e1d323fbc4cf0d1a1d323edc68b1acd18ae38e82c506e648841508b5b081e18ac3ed47f190421a34398839a8fdb08eca3b933d0bc231da3f4cdf32a561b223f0c4cd0c160d0a3e3c6870f8e1f823f3c7a50e991f963a68ae70f4b131c01346a18f4a371a156c52d055a41ba338c6990d4219c412b92e88fc720ac04681e50b0d0e2629f8d130b4a32a218cc82b091a0e246bb81bd0632162a3f0c4cd0e991f7633f8c4c8fb720ac81647d7a67a0e5a3e7d0410bd11f3641794cd19020cca3e4c1b706aa2af23e2c3571eb10b8e1718aba8cf71a24245844a871719fc38a838a8687179c2f58026856f1c5433d420580220d0c102425d84ba0adc72f47c196d214d44a6428f8e460a3a117c44d1711060e11781c303050186987846721e64c3c27885d327ee04340d880608f770bfc18181b706f51ece1ab8d4702a11d8633f87150ec21aca333c82b155a199c04d86f68a0f0b7c1df875f1616043430344d38e461a1420b80e70e621a0c35984f10b71105e39184910bea17cc20b84d32af2009c28382c127f51ec6172882f1b163cf43c98eb90e8e41548bf84908d0b1a146d547ab8d06119c35947a58cfe1c64a9d428f836e30bc14786ba8edf17d43b747a18e6246023cdc67f28f11e5630493d4836b35f441781b508451e4e398868310451dbe2f980268ebf53fc75c81868ebb00bc0c381788e970efc88e8bd913820bfc1818355127508ce41582df0832208c2fa85f30d12009c398871704665634669802d0e8f18bc3168034879b21ec2f983cc82cf22140b347458d1212a49e9802c827704ec07944b78d1651b21afc85f12960d7c25b85d486bf252c4b5835f1f451d0e02c900488830d5416e94a905fe0f440d481b31b8e11023a0c8772a711cfe57986c50b62066a0dfc70d0e2628f20d1c1bf034512a6345868905ba0d5ca0592bf09511cf6339908726691ce633987b517251abe2c98ca48c934d04942456d8a8a27b42b687670c911a9e29f900320ed0cf657b86a7067a1aba254c67f09510a568e6829501e904d640a81348de30a9c37840ef86aa03ba0c7c81f031d04ce38e81328523205c1484439891610e2394c47d0e511ac63588a16812f0f5c04b40a9905602a239bc81f18cd0dae832836a849f1a0c127470590561c1239ac6291fcd1b9e41586e68c17008473445d38ba6182a31ac5d30c69181e2e986068017174c00540098ba60022078c5d301e113562e984d489a3174c26840f38ba603ca318c5d30c611cc69e48ab28e5f527455945dd8bba2aca2f6c5ed156517d62fa8ab28bc3178455945df8bbe2aca073c0e7156503ae0758ab28987130c55945f38be62aca317c62f1565189e3138ab28c4b189455946238c462aca2f5c5eb156517a62f48ab28bcf179c55944cd899a2aca316c62d156512fe25f8ab2899f133c55944c7898e2aca396c865007a21b2395c865007a34b2388c689105600342458aac826b205c09a46f18e222c02076c6f101d90e0642d838085cf217c173418f9042063a099c367026510e6346843882eb0d140ba47298b3a20022f2c8590bc9176642c85d88b9b21642e642a1911e0a82047c82d011d1c9e5488a928e4b21847f447218b5a34e238fc03d19411be63668cbc84db16a4136465590563ea22dcc7231c4914963898524826f0d3c09b433f867e16e2276c6ef19b1099e1b48266884720bc211438b905a0e2a165c713059505461ab815082f319540bc40c589da03121b5c36b188911ee37c847a8e370d9c8b84717804a418a385d18301910bae1f68c8a849f43cc12742e985d60ba22ccc3690b3112663468498863719fc18d40b18d0202c2382c68925f903ee17280fa8e0716d467746f786a631ba2adc67f0ab51bb64108db88dcf1a1c5c046e586aa33e2370c3671e4114263438b2c86c30d84284446185d61182028c78900a1019603280c88dbf20ac6c846d38cfe5132354d3b30d511b3673580c88bc72bc43534509812620bc0f092bf065e2084779848b25fa488c2c544918bc62aca0bec58b0a12124208ec17d02390186aa3806085db0d4c198404d809a0bb2365c04d292d0be602682f88077013401d409f809a027a016c04d00590066026801882bf01340af46c5809a1d1a15cc04d057113a602684e884fb013413e46c1809a345a35bc04d26c51ad60268a0a8d6301344fd45cb809a172a1bdc04d06f51abe0268a3e8d5b013454046ab809a225a354c04d15b51a9e0268a568d47013444945cf809a173a2e8c04d0ba11a7e02688308d2b0134397466f809a1ca232fc04d0e611466026872c89b3) (ReplayFast.packedGroup 6 0x290c1558fd30a46047c09483d9118e24140ea84a71aad047e93a89f31abe3f4c291870d055614a43ef89f7115e22ac4f68b9d17ca16a431c903b117222ec20588ef11fe17a408f8b0f02b208b414281a31865106633f87190dc910165ce80c914de2a14a5b8a5b06820b4432683132076151c9a240a18cfe1af455580071dee032454c927513ee22bc4f58c35163627b42d493bd0c723c2c3d784710141047e30e811f1f3502865558b9d019229bc54294b70142296c053834105a2193481d8db10626468c2a38bcd12050c6633f882b0e320c640ab8a6687f7001c06483fb1a862a621fdc9ed13523152179c0c915be2b9400383fb153216a493a82f313d90fee2f4885f077e001c67a8acd15320ab4336853f0b520cec8d543cf81ea1d2a179cb9d05e50ca60d788c685e737143e782e783724b4a156d46308dd0aa6a9489c11fad074e0e981ff1cfa12b41f18b8284ff42b4555402980521ebc17342718a1e134212ecf8b16bd095613f804c84231c1c55a418fa49a15220bcc82b27d2161c24584b72a8d05de34684c50e9905ce3fe80eb254104ee7b591350ea504de7988e871c1a0952003d2b5000d04d69de8acd14b629bc5558adf05a21c1c2a2866d21c103e641e89eb186a2aac23c861b1c1102860508a8481e720ac20c40a38e0e2b32050ca5b144e29bc5088aaa80d33034202404587aa4474a5b4009846e124c0bc8008805f2a7442386b08017247415640079b8e001c3c689c7049a2b1c30086031eaa17e406482110d56002c0368415104a39ac00b802f008a4c3c2dd91351ed611b49788041234e024440f8ea0808b1adc41e89ed13d627d44a58b1b186a267c5608a85159a2aac52d8a6f108e1514a60886305a23abc79c8135161100be16f92b904761c5c0bc86f301e21344331400b800e271c2fc86ab1b8e1e3405186031eaa0114005802f05ba20bc18180e51c7e097c9e9918100d204ec079858b00620fea034c82f05ba05e407d82a90cc500be0038045001617e430186b5138e1aac5638dc71eaa0324108832909aa52dc16790f3008200bc08d8ac100d220e44f589f513ee2c6c4cf88af150a2b345138a5b15ae29bc38387cb1eba14e430984eb161d01a687987bd0916063a005cdc70f1a028c56386010bf2173c2b382b5226a3dac005947725e250f2022c0071b8e1e3405193d50d1a0114a3e8007008a371c3c680a327aa10c42b080570bf21ad44e386ab158e3d54064821104ba20e44fa899f15822134ae440459b8e17e43c680a327aa1ad47aa80c904222b04423800b05ba3c9c41c89eb13ea30d44cf86b1215a2b5a005c5f91eaa18c46e38603138e1aac0208173158e209c05083370016050a020c68d2542398c92f84cb2905001e56386010c06371c7aa85f901920844020806d082a20947358045261e11342368069158220dc9de94b71cd627ac58d8a8515be2b3452d8a6f0b5e19b454d800702ee4d7a034c2df280a0f3c38b40459cd61adc41e89ed1296011456f8acd14b62aac5378a430a8a1c92022c71701a62b0456f8aab108e217c86540419b8e2b1c3008f550bf2032410886b500d20c1c16e95711cd620f44fa899f008211342b2913506060664420804509ba18fc07c8d8b108d01164208a6d26be0bca020c2110bf21ad40648ac71b8e01a4ab88e6b107a0b7418386031eaa01042b383030b9e06b42b480f91b161c5c3ae80450d2103e64fb88af13ea238c73586b51582290c5428a2714de1f2c30a861302e1011641782dd060606b46c5871729361d7434494b907e23bbc2c5860f109e2b02020c5f9158e371c0349571049a3d5402b804100d220bc10885f90d6a03245638dc72ae239ac0228ac1150a2b7c09b8a26808b17e401d404184221ad40648e6b107a27d44cf89eb186a27b44a5830704e2368c5608845108e1ac48688545235e29b440d811f10be1c2402085d50bae12cc02280f911460c7487e427185ba20b441f4069958e18046e386dd00d2157c2b2846d09aa10fc40f864080d31b742fc8ac70c02371c7aa80c9042201a419484d521e6118413844d5860606b442444618cf6135401885111af50ca656386011b8e11844254069842203242fc8f55158e00ec36e8dc70ac201a412e82718b7a2a1212ec01510561294320848b21e64f540d686c10e3a1f42034c057042203242fc8f55158e00ec64980151b8e0b7c230825d00d217f49ea8271086254c41948ac1109a213e54287cb144d213635a883913ea238c4cf86150c262a145668a2714b62b5c0aa8f5d015e02d403a849f168a36ea424c8490605212e16f9405109306cc36546dd842203242fc86dd1ea9211e3088aaa8dbb1ad441c89eb186a1b622fec2df0bf91b665138ac114b6426c55545fd894a208c6498dc70bf2118412e806927aa1b0438e82210dba1b642fe844a908b2a7c8568ac28d2303c43484137907a27d44718acd02aa04dc05780b5148601cca548049174e066456b81bd26be126c6dd484195724d7c55a483f894a208a419c00d1fae03c40178e1502f116f635a883913da27cc4f589b91636296c5608acd144e29bc56f8ad71b621c1c16885bd17fe1ce40e689df0a96231a418cacd21ba2b5a414ce3f1dbe0c0a413c77f0146271c43b8dc705be51c436080690d95087616e81a90439198e950929487f3198c54242118c02))))) (q (q (q (ReplayFast.packedGroup 6 0x289c52d804915ae1bbc0228ef70115011624782950e8d00b6016800701422b34542870715322b042d289f5133e3ac44f68b9d13522b3456f866d0ec60114a318cad0eca228c4698d570a8601742ae404595822a644fa899f1a1500b60038a99159a531456f802d025a2b3456b86ef0c1e27cc4dc8a85008a0d341a08a27091e296a022cadf005a04b42b489ed1352001c54c8acd15ae1bbc3b1860f13d62c6c4f989b901422b0454284590466150c0228a6f020a289c2478a5b23460534095808513422352082cadf005a04b400380a108b22a145608233008a29bc40c89ed13522a645668ad70dde1d8c4fb88af13ea267c47189f313722f942d2866d02aa048c521933703820e8c783805b0c8a1034204810503f607fc7db838311923c120e0c5430a8227b44d490c516dd048e00380a1150a2b7c566802d15ae1bbc560815503a2029c09684590466011453789ed13522a643b189f7115e27d44cf89f3137216943ea81f5024607041d186450e7a09e420484f90b9224720e0c82f03ea22fc4918279073e1102091ca6f13ee22bc4f989b9150a296ca5b8bff029a0aa44d0891e808b20645668ad70dde183c4f989b913da19b40508ac1000e2a6454284590faa048c513848f14b6070437c8a430a024a140e484a1008a3c14114819d1195070616f83bf06da4f2c17e806b0be608fa091c37d0ad227b44d48a99159a2b5c377876313ee22bc5ce85a510ca055409181c100b6518c2ae4123959a2b5c377815503a227b44d4876313ee22bc4f989b913ea169452d8bff0246094c45c81f5250a3ee437c41d193ee22bc4f689a903a1048e0aa899f11c6016c322833f0245094e1d891a0846711bc4f689a915322b7c5668ad70dde1d8c30789f7115e27cc4dc8b9d0b4a19b44b58253091e289c0aa8c7d038229bc16c82d705220d541198a4285232e743a041c190ca0df40e083d50925094e566866d13da25ac2d28a5b05a2311c53741d18eca136c5b6412d93da001c54c8acd15ae1bbc0508ac10b4a19b477b8aab12d618640d281d1000e2a640508ac113d630d456b848313da2e742d28a8508b22194237812d06960d342598a2683a319b42d286ef034a27ac61a848313da25ac4f989b9137e2e744d482d905ae08b4828905f03a2367c119c9a501ad08b62408fed114208b43db8961097104b64f689a9159a2b5c377876313ee22bc4f58c3513e626e45ce812d095e40ec1d888b70e7a230a0d2c9ed12d627cc4dc89eb0522421432682ee805b001c54c8acd298a183c56f8a8508b20284003802d00920d2c23c89ed15822b343368ef7155625ac16789ed13522a6456680490d9a1d8c521882d034a289c2548822834b27b45ce89f315322b340d28a6f05b20b5c47580d6834b27dc45789ed173a1694432837d034a0f5481d8252805b27b40038a99159a2b7c3368a5b210a12dc4158569150a296c1a0860f13ee22bc4f58b1b13e625640508ac1000e2a641198a6f296e468c039812b0b1600b423980a72452021427588d4896f001c54c8acd15be19b452d8a850682028456085a51dee2aac62383ce89670db43a0425382aa094c86d4493895e0ec420441a585ca0efc0d2448f905e473404981bd2a16162a23cc0f310560b743a2882288df4cb43b74459814200ea141c3bf10f5095629f8c9e825b04b41f2828304a90b8e22c844f05c622da009c12b00250286a8080a088c31a24247440595322b3408cc5a902310fee38e8296879f4ef4a068a6e867314fc39243318c46300a18cc3bf247d0bce02b94aa8563188c2c142a988164634204428589ee13e461c41d589c2338a0e0c2df079d069688e92e50e9624eca1d4009877e0b7c6e285e9244e0024419958d0551028605080c8815320ac15840a1800e2a64572870d0b5206940ea80a103821a043c2800715322b9493a89f31156113479486b3050a0664340844d0d661c3454287190696290c1558c330402289c0de85bf015243cca3a41d595ca02840ea81c0850b1a5478e8dc483ab2aac0038a990e1a3714a04844d236505be335941d08fa05ba0e0c00728c62a6457285a90e1a069604e85e883472b3454c8ef704d9053e3138034823f4b94970813d034902be58b87e681432b7c17993bd000e0fec57280c9150a29bc54c92750b521c344f989eb13ea27dc6af89b911c622bc050811f0fbe14a40e0882f03462b5c339873917324e3c2398477037a07541ea83db07b22c3c45c82dd01ea0ce41988a2700e60cec02d814f015d07560648a99150a07541a58a4305563db481e915883ab20bc58287c88347001c17983fb15ca028408f81a30383032454c927513e6357c3868529150a1f7c4fb88af13d62c6c4dc8a6f277a52dc52d834105a236c40ea8a4303822b5c39c8df3250e3b1494d88b7074614aa0eac3411b620b441558fd313c2071420585231342048458741c185a206dc18c411f8142032431c82f307f62b940038a9924ea27dc45789eb163627cc4ac88ab0f521a943d687af023e068e16e9474823f20ac33f80c914de2a14a5b8a5b06820b446d891a3037a4334749847314860aac4f081c1081640f41d08121179a23f458740a181920bcc1fd8ae5000e2a6493a89f7115e27ac61a8b1b13e622ac6af89ed0e1a16a45378a850d264ef477b808915561af405087df0a52101418384190696) (q (ReplayFast.packedGroup 6 0x1c5428a991582296c2be8a430a7e3b844f689f313ea2e7445589b9133e1554191844d1e522e247a1819915ae1bac0e48b7d0402126c253829f0d92013c31e404b8036001c064804195322b3429f826c803700b422c800700360104096804a80cb20bc6144041800e1164016801b0082012a029c7bd0115012e3408b710162390c26384e52366014a00dc01b019101062f9802d08b21dfc0b983c314d201040258be104821fc49ce404b8786034c1cc40418efe05cc1e1876f092208ec26781e880372a140508ac1000e2a640168acd00ca344c4fa899f13e626e422c804b025a29bc0fc8ad70afa021402083db07b2006c7588153029a18f427d8c08803704b453783d907b62b340328d1313e626e44f689a915ae19ac39987d510ca17d42f98027049a013c60485011f7205344b6801b0ef632b2027c505009d02165668007014200b402581f915ae19ac5608a9900ca0214689404185ba0d9454c8acd00ca344c4fa899f13e626e44f68b9d15ae010443b8d0b144e0d5c02282ff2ade2aaa020cacd00ca344c4fb88af15ae12bc0968a6f021e27cc4dc89ed173a1dfc39987d510ca050c0268c0908e614042fa85f3004e01040a681c7039602ba020c60f023618640208aab105e39149b7414385ba0d940328d1313ee22bc56b87330f521fdc2fa85f310ee009c0a1827b08160554513835705a60bf20a1c5051a2627cc4dc81430f7218644e48aab117201149648a2682a733244fa899f1d624e2c0a6c5f50be650b40a1c8c3119e169441c89ed173a1bbc77488b723264b249d0412d8efe05cc2f982e507860e6c069c23b00a717d4013404b8142001c2be802d0e6611643ea80a1000e21945428a9915822b3452d8065068233ec4f689eb13ee2e7458d88af00962b5c02994b714de12bc54d8db3039a043c057c0af1d06034a087c15307461022069d2e91d8213b2057c66b1d8a40844e184ed1962117c3bd409b90323cca029c77f02e60efca7f85f50be6456a025c459005a1dfc05087bd0d0e1f1c80587f70e9e131c8798feb0bea17742f080af0fca08e412f8235066e0c0c01a958d27ba043c0a1402d81920284003857d00a6012c22c802d0f1e0284003809b277a2a1454c8adf158204b441a883919fa1bac1a580d3144d04b629f8a6f13da27cc4fa89f7173a252c4dc88e3133e22bc2ab85550646015c2268b8915ae277c16c91032ae6290c37e9337025a2ff42ea8f3900ba12d416d412d94860c8c18388470c22184c0a88171144d0416961805c81a7093c372409b80a600b404d883906320d2a04dc09b15ae012c0038a9901422b045428053005a14fc4f68b9d0aae015c4fa899f064627dc45789f313722b7c4ef894b10be0b941be830706320efca9c907d14861d7c1ab86fd01a6289c99b8fa30bb631f42238613054a0f947b7409b8096001c0508459005a3d0438a867f0a0d014e05080070afa012c22c802d0f1e02840038053150a2a6456f8ac114b629bc29f8cfb05a227b44ef8b9d025a2b5a029cadf005a014c4fa899f13e626e445589ed12962e7402584590f1e0284003885f150a2a645608a5b0a7e026c1a08ad70aaa2eac33989df089a015c16783bf0f0641f43af810d1486066406986070bb6135c25a8202813714fc22c814d0059014e22c878f107241e419d833d1eb213c43c1404b800e02842be8adf00a6012c3398ad70cd211c2029c04b0ce6205c40a880f020a00b422c80a10312026ca5b8a851582296c56b834119f61c54415805313da27ac3178b1b16b6310a029c78f0e2a2e24a3a882b0fba3684029409b80962054082809b005906260258673020a1164016878f150a296c56b8aab06822e242268c9c829b1e3c096cb89089a155204dc2df077e2bbc2fa85f303122eaa025c02d0096053422c809b105e2d3c0508ac1150a001c09681fb02a2183c9f7414d80960c1c082802d08b2001c77b8aab029a2b5c0e893bd14de07ec0508ac1150a0d2c5218839208a1bf44f689f313d627d44fb82d905ae2e744df89b9186a267c457933703fe53047f68c3883ff186430b822d0aea367c63e8453074242da0fdc46f10ee48fa0e8c1050096053456b8aab005a0c641a58a430bea17cc37e8c4903130b9c013414d9afa00b2096c82f1af2509c12785d10b0d026e417947507163bcc317809b178d012e082814d01422b045428a5b19f627ac58d89ed173a0d0422c802d0f1e001c09681d103124ef402541d194b62a1422c874703a229bc6288db10e4606dc15d81bd04424dfc00a41d185be0efc2ef8eb8809702845608a8514b633ec4f58b1b13da24e422c802d0f1e06245378c51296e0b443918c2f036e1a1420b868301a6012c9f9838683131164016878f05be0efc26985f50be6009c0dc907d05fa0dc41bd844d06de1ae2096ca5b15561a7c09683cf089a0b7c88185f50be61e4c81f802700ae1c5a0a6ca8514b60d0422c802d0f1e001c38a867f171211342fa85f3193a16e45558711190904b677b855480a73d040c4867f0f1e12442fa85f300a616e43b041238e6e51d2082c0071531022e415922a805b032422c80a1000e2a1454c8ac1159a1694016870b19f63324045402d800e2a640508ac1159a27b45ce8da90059022e52d804915ad02164f989b913da001c54c80a1158216945668a8508b20cec1a5834d0682) (ReplayFast.packedGroup 6 0x37e207bc71d110620ac3de8ecb0a121f6c7778f89242e161a042c0090a7e021204fc007013d038e447816b1fe61652068c093205e1652058c0e71c3605ca038c071106902a62f58e1a810f1fdc60d40718ef227b201ec00715d500b6311858680170b1438e8c8e801300f4003c0c9000e540400440078192002c0038c97001100760ce82008017032400380091512001c005857d001200b42e1801d00e2290c5668a5b15322b7c19c8a6e805b001c2e188850059002e00582dd000e0d4c0438007110a11bc0b383d109ea181a043c007079222149c0840080e3002c0038885079231645d8403782c60fbc216401d800e22141e687970edd00661ad8361002a2ea2005c0c90013001c0048ae51582006400e8a990016290c38780372782038c02b81b907121dba01bc01d001215f4572800b14861c3c41a89f31372006452d803700e22b5c9e38adf03f61a540584071806e296c00e80090afa2b940058a430e1e20d44fa899f13da2e7454c8019000e2b040388221002e29bc1688087277a02a477b85cb017a1e643b781b91dc902f61b4816500d60342054c0a90c1e3432043c00706d20f243b78d1d236606e4307844d060a02a41794071803219fc0058a4314b60d1400e80090afa2b94387883513d630d44f68b9d15322b0451381ff15563bdca39835d18fa185c387883513e62564455852d00220b2c378844d065a2d0410340378016290c52d801d001215f4572870f106a27cc4dc8a9900321a4c29f8d57089a00dc56b93c715be55dc34086950d6500de0038ac11532290c38783890afa20d44fa899f04ee296c1a289eb163627cc4ac8d5f07fe19fc8188aab1056546c537852d0b1e347416886450c1e185407f8037014e04da01bca270ba2004479585828017007454c8019000e0f240048ac115ca0ffc0fa8115237201c499f8deb14b643cc8868ad700ae29bc21891c7071227cc4f589f51abe26e44cf80bd15be1e749de867317fe37cc55d800a803b2b1c00cc007079200245608ae5159a1c0400e93c101c60d4c02b8199006e2a642be8d13071245444f68adf173a021c07b80190eae1dbc2fa8cdb035a2aac0e89117084503de1a982dd03120692043c007079255c43b74037800e038c0cc835327820f24560841500de289c2d9915115be203458b8dc70516097c014c2651b0604c200ecae5159a1c040048a5b003a290c1a28faf13e622ac4dc8029153215f401b808715ae006433593c703921d5c5ea8adf0f521f642f987f7040243cc0cc869706e1021e01b8009005215f454c8acd14b6007452183451f5e27d44cf89eb163627b45ce89a915ca1c04560800707fe518c1568d410a5a05341658a6f05a2381c2ae86450eda048407f8e86806f00240148a99159a296c00e8a43068a3ebc4f68b9d1b522b02014cf55159a296c00e8a43068a3ebc4f989b915ca001c0148ad7278e0492014c01d000e0f240048ac10052289c1b486ad2702054c32f85af0e6e04d2014ca5b00122b04566801d14860d147d789eb186a426c555882b0b661af44fa899f163627cc4ac8d5f15ca1c0400383ff0cbe14b400887370e22409c25682cb0866116c0148a6f166e2b7c3ac915101ee3a640e9832c8053001c08480f315be00dc8629150803b2b94566870100122b0400e8f55153215f468989ed173a2a6400385f50be6051c370401d95ca2b343808009003a2a642be853f010d0076566800915822b940038029144e00742d980190eb204960928ade8053001c1b3800926261ab40a98af30269007600383c906ce35fc0fa8a5b159a1c041ff8a27161a16cc85889ed13e627ac4fa89bf1abe30d44cf909b003a2aac415852d204e546c53781e915be19b43ac9151065a00a4a3341e99056001c1e483671afe391441185530c02180c24586e10ac2196205ec78503f600240f48ac115ca3f0c38c876f0bea347478e860f09ca32145838491156e4712054c00706d20f24a3a8655105602a42c580bd060a06e43b74221800e0da42f98f5883f71e14003876f0be607ea101cefd0f9907fea3a86550ba219620fdc6810fda1334305414d8bea05320f4c785000e1a8409241d1927656340dd868d004a1d4c30384ce83970a540c291cc831306240c9cefd032506961a982dd03123bf409894cd259d0626343893b1b0601a4368417180ae1b820a9c00706d20f249c0806d051a2034092815321e636b449d865f24aa1e343a987371f15054e00384211d21053658b80070d0e1f1c2f987ed004d050e2528e22825b133c248410f94ca32b452f40d39f7e1242004c0090bf23f42050c5a9152500260038993001101c63f780068013001c1e580090142001a004c5f915ca2b3456f875900122b5c54c82550bd100265668adf14b617e454c8007110e17a4004853f14de1c940388a42815f14fc70e40a18b46038a004c5ff000e0f2c44380090505022e30a81210c7d021633a909712d501963098588809719cc0d2402d877e0b7c1418bf127ee04343af401b98fa1d0a003c0c9003600b422c8007153214fc025834b184e09b4566404b8036001c54c80a1158214fc2be804b05ba1164016877f1dc227b44f58b9d186a1554226808517122b5c85680651555021600d800715320284560857d0a7e3b844f68b9d1455012e0648459005a012c613833d00361dfc39987d50142))) (q (ReplayFast.packedGroup 6 0xa0c4ac853f01ae0ae4a318a2718ae0bb40b48a4285db223c72c8367085d0a6683b955f208105a60ce909d12ca420a06bc88f06d210ba026c01d0afa2b3441c89eb163627cc4dc89ed178226a400d801d15ae2a6404f8a6f14b619ac3778d970faa3df40f482d102e6007c45b804d0506273c14c8ec4803700f4566801b02d22b5a023ca850dde49b200dcacd15ae0d4c00d801d0cd61bbc41b89ed13d626a45ce8bc102e62a6453782310ed62b9402380e30a7e289c18e828305b2035a10cc4c9111e0d4c01b821884631bbc1e142198eae39640fed2a11011011e4478353085e396200dc03d159a011c94f923513da26a45e08b9d13d6007456b8a9914de15f45218f250cd644f47be88a30382234c18e82831756355c16c801b00b906b61a9882f05ba1fdc211868f0e9a1d3c266818d1dfa0bb2023c01d008e15f441c89ed178229ec20981698dde03be24e8a6e808f493441782dd05d6007441b89ed13e627ac4d48b9d178225644dc8ad71532027c5608a6f159a15f43ea8f7d1b2e19ac1e181730402272402380ef0a7e0864038831d0036355a077c82f008a1d1c2e88582808f19ac23986c320be53cc3dc401d803a00f2021c5b71e02010c77e83ed0c524f6492885f7035a4e22021c35303fa05a200ec047253e20dc4f689f313d626a445589b9163603bc56b8c5114b629bc5668a430df21cac1ff82d10cd607247928b39009a0c54683828307c6140c21e80431bda231c00e88a0808f00f4926804714de20dc4f68bc1159a1cac5728f51106e27b45e082c50461127641b89ed17823d42118d2510786092c1e287572a5d011e24e803d008e4a7c91a89ed135227ac58d89f313722f045378ad714b62b3452186f90cd60b440f48f7d1e4a341c59c88b928f5011e0238a6f249a49b2023c49d14de2a14023924d159a20dc4f689eb163627cc4dc8bc1070a0e9c1d48ad714b6027c33582d10faa07a46cb804d050622ec45f854b139a0a62023d24d093a15a441b89ed008e06865e0824a808f20dc4f689a912722f044f581f50aa21ccc56b8a5b013e2b3433582d103d23df40b98287114622ec45f88b70a9e23fc48a81a116da1a743ab81d7051a23d41cf8047046111560368fe30bda1b82146c367101a0a3440f87a70ac6131c978428d86ce203416288231c8a43cc22a84cf25e20a34941449d807a03be24e80ef253e49b4537449d81de48d44f6882f02162a120ffc1cb187d042e94f82dd06a608cc16e8f3f1c7e4f549ef40efa49a20dc4f68bc102160ffc537916101de3962085d24d106e27b45e0835505ba126c1c2839f29520bfc24e8e59021607fa24ec1a9105e031a24dca8509270b742f6856284672b34085c16d15bd03be1aa882f05ba38fc4118f3f1dbe20349e980ef2302042c119448f95ca296c537870d24dd0ed61da8e1889071a041a180250c161e2426687ec854f4fac1e142578ee60a9c11082571cd900ae27f802a842b08542cb42799ca209e406c8898871f20bc1c74323a7d60c8c56f44818752532223cc47d088111be5678aa314a6565451d859d08b71ca441d414b8022052a22cc6110ad9114e1f990bc888f1d5c1e144458b5201c2220cf170022071c7b986c88857058c44785f7201e10aa0f2c989153100b6415858d05721e2c0f2802c88671bec2d4883a82431ef4090442d8162124426784cd165e1f5a172c2e5105e362c79e8683284e4f543d0442193da2f041c08df88297052c6fc44178b9a176445c440d9fc610062f6802686f32b9c1bc414d829a0f9c1ed84872a450fee1f38d1a87cb1ef434390b90e9a04dc90883fa87b70b944178ee305d63202004c0091dc9012e004804a85c7002417140618012307a003c00700c10f6600486a687a7002435743d1800e174a184c009061103b600480ec879f00242cf43cd8012149a1e5c0090c990f26004844484cf001c13342f180120bc2125c00904950c76004831c8787002469341d78012075a149c00905250efe00491408763001c93343a3801252021d0c0090ce902660048098873700247e24389800e1c7a1c3c00921c102de00380b6870b00244944383800e396a1b8c00721b10d960048f7e86bb002457d435b800e1e8a1a6c0092b0d0cf60048cf28673002447b433780124f12196c00915750c9600489f88647002472a4319800e2caa179c00922910bbe003849c85cf001c9d842db800e52c2118c00904610b4e0048c888597001c9d741278012049a163c00920890aee0049176855b00248b642a58012459a14fc00921090a5e0049046852300244ff428b80123de2143c00911f10a0e004896a84f700246e742798012175a13bc009070d099600386a284bf001c52c4253800e2892126c00715a908fe003860c846b00241c24233800e0f4a116c00910d108a6004873a844300244374207800e2902100c7770b5507fe0038df9159507ee11d81cf9fc6009a026ce0d039e01320f4c0090eea349a0e9c0b1072e3ae499e81d18e8e133424841a58ad636ea0c4c72b15c905ce004877710d6095c34d414d8b6e20bc17282eb0299059e28c888f2542200c40285330649054e00487711a4d05367c48582828f1f1c733413789c6200a07bc5b701ed04963ab8e590d0e1ef43a7874d242254dc14b41218e9e2ccc4028287058d04567f18e1a8213004405240ff9786) (q (ReplayFast.packedGroup 6 0x1fdc49d90f316d601bc13993d486931ef434382230ff10cb6196801a812b0d4c16e80950f8e064a196c82b0f7a1a1c0fc8e450aa61c1436f84cf0e3a07b45ac41fd8eae07f2192c9ed17820b6a191c9ed178207f20c4c31d05b2401209fcc61078504b60c48acc812b0d4c16e882d0f8e3bf437b85c1299a1f3485981e7006a025409f812c862720b437f42c78cfe56c214bc83913da2e745e08555289d0a369df8290850b057c00d4279907209465e1822c83fb4e5453741d981b61a543d941838142052a0bac35503b1052e0388a9281b311f45bf80d880532f045ce853f07962a9c3b4802881b315cc22040858e724cdc0a540839cb20f0a00dc01b007901d637586fd0dea1b9451e401b803629bc5428ad70df649b2027c7f7263d006e00d803c80731a04a3e401b80362b5c53780750072027c5728b030dea27b40a98b9d1782252c7bb804f0e66020c54c853f1ca241dc7be895f073e22ec08e8a5b05a20e8414b80850cee036413c84ff2a59047606a8057208240fc2d68aab01a2289a041c04f013e047403fc5fb0d2a106a027cad715ca2c0c87b89ec808f4fac116403980ea29bc56b801b0d261f540608a430dfa011c54c803914b6013c1468a4314b607241688a990a7e005c21985a913da27ac6a78b9d05062c6c56f85550cd247843be844d0d7201cc0cc80cf2586289a01cc075008e2a6429f8ad70036030452186fd0faa29bc3498307030618e40fe8aab27ae4b44624843308fa113c4f689f313d622ac4ac89b9186a0e6c5bf8e091e9a187401c84410105011e00d80c1148601d45378ad700fe296c1688047155605d42cc8a270e521c0a0bacaab0a8a1bf45608af3106e05d41c389eb0d7e42aa023cad70182290c52d81c905a21bf43ea83ff008e05b45138ac10b6620dc94289f313d60f841f188ab12b226e458d825123c101fe56b801b0182290c37e807503ee05a45608aab106e211c2a28cbf13d501d65378ad700ea2b9458186f513da27cc4f58bc113722c6c61a8f77050a296c168807f15323df41b28e5111720b1c555859306260bb663692d4858f01d45378ad715ca2c0c4f68bc100360a1403f8f7d1eee0d9445c8a5b05a227cc4dc89bf058e290c23d8648858f027c56b85e715ca027c5b49449237243cc16384b1099e0c8a163c623092217ac4e091f320690a1603a8ae514de2b5c58189ed17823ddc4f58c3513e61bd404f8639003601fc54c8f7d06ca394445c88bb131a0b1c555859308fa54147a6808902561a042f38c6d0c3e2da4142923f0d2a312a163ca9906a60b7456b882f0662289c15c884303ae290c8e48423002206642188b7d17a2070c02c88a083af06dc2f3938880ff262404f407594de2b5c00d86930faa030452186fd03ae296c03f8a99009e01d4146caab0b26116a03aca4303920b4437e87d507fe005c21985a913e627ac455895913722c6c59c91e107c20f8c03980cf144e01d496140cf82d60da42df80ce84a32b5c5218a5b03921bf451382f900eb149403a801104a237b43f4850309f612b2027ca9903920b4437e8ac10afa20dc9428385078627cc4fa83e107c60ea41d389b9133e0a3487484df09c218f46ab804f0a750a3641b89f31372105c6fb947b271d01fe06087d513122b5c5218a5b03920b4437e8ac1106e4a144f583e107c62c6c61a91e1051a2aac579807f0ade0c92146cad714861bf441b89f312b222ac5608a5b03920ffc0238a270d6a0be4292801104a214846f641d78036030452187d514de2b5c34980d7030617ac2f383b683072a641a982dd0dfa15f441b8385078627b44f989eb073e0ea41d38b9d01aa0bf4a9c8057033215745d584e103ae205445b90e903060cb213ac39f0521092636d86b9036e1a52011c02300420f1cada41f785ba0d4c73a85f7076d02f605e83b70f3e07dc2789102819b0d4c6a3824f017a1e7c1db86b308ca033211ac249147908c637d871314710346068859683fb030416e882f06a6038c13a863a83ef00943408ffb098e492a0d2c24f0396054435c800d190905b62fd9251004a06e43cf860921e62dac2b282cc82d3030416e83531cea0edc3cf8469220606d208ec367036e1fd40378ffb0691035e16e83531cea17b41db404786d216ec02a401b807a006c56b8a6f008e2b32026c59d1555006e00d803c80530e9c110401b959a00a400d8ad7155629bc52d866b0dde0b4441b82c713da27ac1928a9913522f041418b1b148605cc2a281a5039a330447d921f16da2f7c3ab8e5915ca0a341cf872c80532b3456b8a6f003619ac377883713da27ac4d48bc102e62aac0148ef715320c741438f7d0b260b64310402980362aac377883713da26a44f58c3513e626e44ac88ab178219ac1a982dd02da2b7c00e898900522b943b58bdf03ee0882014c35305ba39d4555888f0992166470d8a270b4215cc5bf8029006e07f2014c599144e1f5431c8aab058a11e4521401d85ba20dc4f6835302da2b7c73a809f1582386c0f484210bda2da42b19389004e1054406893b0051006e566801b007a0134a5b801d15ae2a645378a8514b619ac37783a505a20f6441b89ed13d627dc17989a9178224e414f8b1b115e05cc65c823504ee047473e404d959a013431c801b003a2b5c54c8a6f14b619ac377823105a220dc72c876b0eea27b44f98ae5053e) (ReplayFast.packedGroup 6 0x15602a800b0036034c6fc8a0317ca20dc41c84e907ee0462069c01b00163e9438a82c700021d5c369925104ca0fd202ac00b003601540698a0317ca20dc41c81bf07ee13a2069c0d300aa000416d40d380aa00040fe801a813b43cc13a830280ab006c077800a8003006c005809d00aa02544f68bc10152000204ac67f106e20e437581bf0b1a0ae40cd808d811a06dc0ab4029931a187a004cffb078e19fc38c81df0a3d000602a809d0016006c36981bf106e27b404a800115320f0c53780090e661d6c19382c10052052a004c00b00361b4c0df883713da2f047be83c320ee09645ce853f13d6252c57287711ca2257c45d8a4314b623442d48d5905a24104004844f05c6000c0cc81051141000604e800b00361b4c0df883713da2f04116809d27d6025404e800b003608443998ae50ee21dcc1888a6f0752034c02a819b013a0254005801b0da606fc41b89ed0d261af445d88d114862a6452d8ef705a2355c5d582830012113c33e8199000204160c0810481a720ac31194750caa0ac4879858b099e034a158c82b0caa16fc1584311813a002c00d82cf8da606fc4608836812b0274005801b0da606fc41b89ed1782084402a82b7012a08b404e93ea858302843ad86a8856f27b45e08b9d153209ee83b839f023900a656c80291525015604e800b00360c6c0df83c30016084404e93eb00aa09ec233846921e6494488c90a484f746cc928405586d2171402a4211813e0276005801b037a027408cc713148502761e1801b001609ec38a81190daa19fc3ab86b3089a027415b80310422066c057937c842306f438a867f042102762be809d153109ee13d83c28523183c5558ef72ad109ee41b89ed173a046400d800b0e2a19fc3ab86b3089a07749b487150cfe1b540de8c4d0423195433340cd86a60b740de80170e2a19fc0668193189a172a0eec715058e0d0a0e7c83713da2e741c2955f0ab906f638a867f0da6147c0db81dd1bde1e7a08cc83713d630d400d800b088e03bc7d28b690e2a0b1c013806f01aa1eac879902b24a21c543d590f328ea1b62077cfa50e2a0b1c0e740538e2a0b1c3de80e11da63d0c77f90d500a6226c371401d86a60b744158335176a162c1f794dc8017002c67a83188017007400580ef021e27b4202410f9cb226a45e082211b6e043c1d28a7914e219b4656410f94ca19b408740ef8016007472c821102321bac73580ef04f60cb48b0829114062bcc362892d00da0db408380fd24a24f9416782c1296e178c18881bd26fd084600e800b1cb2006c07983190dd60cb4148858d056a220c108432d81de0e9413d432393122bca150c323106d08462d7821084f71c1c53c411994de002c00e8e59106e27b45e0939481ef1c1c9b28118801703dc00e800b1cd620dc13cc9ed1352058ea318e52801703dc00e8e5900360d9c38e82c504f2058c00587d3054200520b1c88f058a006c38e836704f6058a13cc57d04f109ee1cf8b69052215f4447925a834306844f641638b22537c213801502c6506c9f640f7865a006c111827b003a03dc1458285026903de00d871d06ce09ec00e8e590736005407b90ff073e0a4492886b4873720ac38e822306ce4c3c2dd862b00da13c43f18161226a35dc31a432d9cd60c6600e808285172bcc2cc86c4850b04446e5427b84f6280c5f28837107239ac22a89890d6909ee00e824a847339ac16e8353043603540cc80570472451c51b8bd1143908e616e8a1f17a228ea07bc015003a006c1b3871d058a088c11381330332223c35a883913da26a45668d2515bd03be3838a64803b03bc67a883713da2f0400e823914dd03be00e82851cd603ba059c9ed17823d44537408b90562cda00ec01d025900fe5728de50785007607b801d0eae00fc0cd8278807f00743c08b691c3601bc06a803e803b03dc00d801d033609cc735883b00c327b45ce804f9532518caa7401d803a00fe00d83491cd603dc1ff804f106e27ac4fa8b1b186a238c01f86390b321b145378a431556296c513854505a238cc03e85730022186c5f68fb5016500fe41b89f5133e27ac61a8b1b13da2f045f2804f15e62b045668df9108e09ec0f48a6f1556296c3bb8d370c7e0b440458e86803b006c1a480f703f203dc579801b069239ac027883713da27ac5f28bc1129630d45608df9108e2b3455587771d020a2c00e8061007e406a0fcc35305ba39d43de888f0b32132418994691f424f7c122802727aa13143a840f7809e010400d80f70eae088c73583c281ef006c07b87bd10561a1c07981f90e9e154c0f6870481ef1a1c38e82c501ee31342bc820d0a6d07f60fc81fc84732a145728e37159907f62478a84822b47d4116404f809e04b2054c7570459021e4e086e0809f04541428e6b106e27b45e081fd009e006c08a82851cd620dc4f68bc1065a1ef4343874d0e9e1fdc7c5893b21e6021c0f686e927ee0d0c18c82390f4e0c0cac6837a810f006c3de8086809f006c08a82851cd620dc4f68bc1065a1ef441580a900361a1c027432d84ca0494abd40f581ea47340f38c012b1a4f4208ac01b065a04540cd82851cd620ec4f68b9d0736386c2f5894087370cb400d811503360a14735883b13da2e743de86870e9a1d3c3fb84c7127643cc5b4830300ae518ca5542738f7a1fea08ac7bd0692045434385ed0e9e)))) (q (q (ReplayFast.packedGroup 6 0x29c076924d002503b616e824f2645004e56b819b106a27ac61a89f31372256431c8aab159a3bdc54c847d1e9a19ac6558b8720be004a059c001006e025406d83f88157000401b82dd012a041c1fc4095800200dc04a834a81331d343a784c7099a14dc9944095807a0b7401b8001067602542be80990dd64934991923f036e1a0c16582ef08d61aea04cc037016620d204ac03700020fe402ac415076230fa01bc03d000202ac1bb80ab0002043402a82dd01da02ac04a888f00020cec053859902d602bc7f982310336042c20e80230f3e0edc01284d715ae29bc5218aab153213c458591030d7209140cc8037053a1fcc3278adf0ce6044c08e839f05f643e403980991e9a1da4115891b04b5044e4b78b9d06160a1a04cc67308fa01cca058f4d1fe20264218897d038e070c16c839106bd00de2cc8a9902d6132444780371ff24e6417d87a9254243e456f8073061a35a47a6410b833608c428c8ad715562b3454c804f20020ce2082c2c3068503b60558055000204342f3834316d20b0c05f40c18c4a053a055c1050156030404a8ad714de296c5558acd05a203b2082c0ab00022c3402a800106760412055c0c1058a025402a80010432042c0898ad714de2aac56686ef01560f4c54c40ab944e168456b80c1159a1bbc2a2866b09920b7431c87d5067639d42b184d708fa048ca0e92011ada0cdc4dd84510c360b6416b895b123622749448967015614bc256412395ae11f451385a101822b343778545058a18e43ea833b0f524e6470d8adf0f6a1edc091895512fa15cc2b89288824711f42d086ef0cd626a4141869b031e0b5c0cc865709564a0a089c10b018201541628219012a16640cd80af15ae2b3464f8a988217030402a82c504320254000833b020a2aac51385a11312518c41841058b22179c5b44095800202541bb809500aa0004068810c812b0154000833b012a2c3405ec3730b2202f40a083fd16d214d40ae40bd8f82164204ac0c1058a015402180d10432493415c8ad7159a2a64a318a270cd61a644d7897704aa17ac2f3817120b10156000809506ee025402a8af30182493441a89ed13e626a45e089b915ae29bc52d8aab159a11f47be82d10cd61b1c1c3817319860734221409580aa2bcc04a80bd046220d44f58c3515ae09fc56040bd812a015457980c115ae2b045558acd0cd6211c2a28cc90612108204ac05515e6000419d809515ae290c1a786fd144e20d44f6810501ae3bdc54c80170b9602f4550833c820b29bc5798ad714861bf441a89ed17823df44f58b9d135200041a78a27159a04143358f251dee2a649b48189070d04165e0810b082a30fc40e839f16d224ec110875710020e0a04ac0c1060e0154579800115ae2b345378aab0cd6332437789ed13d626a45ce8bc11efa05cc04a8493144e3bdc54c9369063a1d0c81f409583ea0ffc0538351126a330c45c4055800202541bb809500aa29bc00080c1161a029c926883513da2f0424080dd00020cec08285bb00da4c3c41081611ed6092c11692a113b21d5c37640dd93522f045ce8ad7159a296ca318a990cd605cc14f855d227a18ca04ac0550faa000419d809501ba044c0b481230263210c0da412385ba000419d81cb05fa08c41cf88c11069044e94f883513da043405381ff0ef22a62086ca27069e290a06ec095105e0154000833b01ba043406b88432392108c11885d1106a27b45e0811301860af4098839f2991044e3168de2821b20bc16e830113da2f0408581130c5a092c3df84cd035a12440868e1a82271bdc77e80c303c6291206ec095105e01540ff8295239a024c7fb81cb02a21d1c0c8818d0462162c41a917f0a2e27b45e0875504964e243c881a4812b01543ea80c1249a20d44f68b9d178203740898acd144e2b046ea82dd0ac6009441782eb0186030412580950f7e13040ca4113906a27b416e80a70ef22a64082c56309e24c3a06ec05501820004926883513da2f0416e882f05d6030c16283ff06761d1c24d80dd0ba2160c2c384871aea4f4c19581a92505037616e882f05d61d1c06191cd0126083c2c584870a2e56348c0872f0dc2009477f864f0495030e4178c810ded02563ab8df914062f9456b82af1599015600080551cde15f42c6800106761ad4133845500da4c3c0b084f116d2030c1e8843f0226160c611941b0c69015641786b50afa024c7fb8ebb0a2a316a029c3670a390006000803c805b20b41aa81e125c20d843828015043a4f4a00dc82d073a1d1c00e400b8e3a0b1400c82848003006c0058055005a02544f68bc100020b6c00d802d000207f2016c0550016006c38a8053107227b45e0822d0036002c02a8715005a014c00087570da62e242268297024602ba029c67f0b1a066c32a8660805b002c02a801b0e2a000433f805301ba00b414640ddaaf615f465340538016015400d871500a60b1c000867f0eae1b4c069802d107227b44f58939163635f4a5b8a6f15be2a1452d85cd074a1d9c1688cd104ee03745e08f7c81bb228c06e402d805a066a069c2651ec60fd202ac0010016006c02a80d3020a06fc1928836820b10643698d5107ee0d6c2798467002a009c879826904de1eea069c00101a6015400d800b013a06fc150409d8e3235441fb81b70836119c274806f0139034e00093bf00aa002c00d8757059d) (q (ReplayFast.packedGroup 6 0x10443d382270172161a03ac00129d63f42027c019013d00b61d981df0ffd006e1c283c304b200041be877508ba073a00cc03d0002006c01687d529d60ecc05380171cd600cc00c82c9017e01d40388104803700f400083b306d21644a7580a7003249340af801a803315f441a801913d900b601e8001005a53ac1b483b3014e005c7358033107627b45ce801902d6223c851842907d607c40274019973a26a43ea8163003201560388a9880670004a7583b30afa066c0b5888f019e428c04881f0805b0004a7583690766029c2c8803d0afa2a6441c89ed178200cc926824b005a08b2019c57d107227b45ce87d5010601c400cc0011282002e1d982df03a500266a18a4880030004004834b001200041fc80090002204c004801906c2015401e800b00020cec16e851d19ea066c41a89ed0012047c08740198012002c019808d036e55cc12782ef00ae443435c844d0032036c0cd883513da2e74a55408d806607d40058a6f1532006406d8aab0b260252019c2dd0012002c083803a8013000400480330219020637a92dc80670024000803306ed01d6a888a2e806f29541a28a3c806700f401b8081006600240058075003208542f381bf056e508203ac0370102093c019800b0032034456b8aab153201d494589ed173a2f0413d85e681030b741db8021205500de0048001021a00240008377001200640058c610066034401e8aab159a2a64572876b07a500ce0048001021a000419d8009002e00640b5917c8013000401b800916190076510801d054a4ffa004c081006e00cc00c81f5001605ac004808d015600f2046c08d0079002633f80530e321b4c6a881b702ae207c00480b709e60dac882871a8157066c0058cf50ca227b44d48b9d17822aac5668ef71532518c57283bf0ed63d9405e408d810200cc00c85bf015619fc38c808c815702040058acd15322b942d482a4810302ac01bc03d006e002c019841901020ae432889ed173a26a467a804f083218140b14081806e00cc20c8307003207d41ff8001014e03441a88935007a002c67a819b106a27b45ce8bc1135204545558acd15322b941df94ef1eee22e2019c001006600f4586800b006602cc88680c3033620d44f689f313d62e745e089b9163630d456b8a6f14b62aac77b8a9915ca0efc7a68f651ca23ddc45c808105d9030e0058001003200cc05980c30676032c54c8ae51a8a2b7a065c1b70a1a05ac06587871c25032e0db8b69237237bc3d390f31ff6009c38d8439295a23b41fe40c3816607d40058a6f153200f46a189ed13522f047be865d1a8627b45e089a90b5213645688ac306ca11743b580bd8ce2024a059c03301570064000859b161900ce01e80b3015600cc91f8b690032002c886819b106a0adc2f340b3815600cc91f83c516d206dc16e80190016000419d882f01b6075c1758abd229e3e240618eff1c52161c23985170b1a443441a864f13e60adc4dc8371049902ae019923f16d20f1c0058012812734f441a40338032002c01980370125025601e853d09b220d44f68bc1173a26a44f583bf15ae2b345728bdf0cd63a0c0b9831d25d1024e01e84d9144e2a642d6883513da26a43324087899a17ac2f38087092100de16e85630bee0062019c2dd01a2041c555819b153219444f689f3135225644dc803195ae2b340b78ae48033002c04f4013aae62ecc23484f50491002e000800b1026004c00583770001004e005801300020cec00c8b0d111e0b1438e859124b62da200cc00100160064586402d8eae09ca00cc00b0032004c0de803d00020cec01685cb0062006e72c8ac100362b32018c2c50e3a09cc1068e1b16d201ac0b295490d9e032c2848d8c805b002c00c8013037a0d24579802d026a17b2016c06d0dc204d47f140198016000400c837680471f0c29888068033000400580191619007612f834704a5006600981bd0016000419d80bd00322b040af8acd0706006e56f9463169900660de839b08a9002e009800100160cec00c834b05ba1c740f092e525c2194c89c813d203a12a4917401980160b7400980010676006418f8f1f052a194c6e08093105a2f1c07a4019a5ca4b840168653081d002e16e801300020cec005867f0e2a0b1c0118b0b004d002e00e801300020cec005801900360b74416803d155604343668ef71532064c2d487c3009e25bc4ba8c35167a058c01881e719aa367419a403185ba000419d81930f861324018807328163e7c24484cb0c1e146a018c2dd03261f0c0b5801900361324447882d066a43e4035958d091238e470d84cb1f42056a00ec01300020cec005801900360b7441681f70b3239d41458e6b106a27b44d48bc1003a386c0fc401d806e0e0c11c839f0441006616e80e30086006404a80310f861234314838b19aa291400e400b80260004005801b007a2aac08681191f3a27b45ce8bc1006603344a0403385ba0cec0c987c3006612a420a8c3f073e2da486a822114c63e9425f87550705006e16e882d0e3a078497b82c5022240940cf841f08c1002e00987d500020cec0058019012a00c41c5857d0d9a00f4521810d15320d3c04980710035025616e820280331c74162801880170cec005855b08e100de103834f04a5002e111800a8027000401b8813006e00041a5803700020fe405980ab03ea02543ea80010676) (ReplayFast.packedGroup 6 0x1c16f8f47073e024c11080a129c2280c5f2940324ea2922040c08100ea0256000809185be51d2040c007012a024404082348123029c0008017000e006403a875703b2024402081830ee21d6c04a8af9106e27b44a5838504b22a6429f85a9000502ce0038ae4812b0004003801900ea1d5c02082df06da06dc7a38f590a1a46ec1cf910d0d721194272958d221e0b041d140918b7e0b7c31185e70686444c7ac81b90806501472f80bb06de08dc2c286b9087e563203ac091012a01d4004c017000e33d411683c314062f9441a94e106820022048c095012201d40038cf5000e0a6c29f8a7f0e66005c05381830ed61dc43b98a79149e0984a018341074602ae4f6894b000502660038f60812b006400082df06ae20bc8e68f1f08a6084c6004091803216fc000862302f2000400b80070032020c19884d9011b204c1e1408385be1d5c53f834304760eec006851280eb0064003800105be01b4083928f24a217dc1dd9227280a105449d8073027629fa039c017000e2be409f40618bda3f8ca9a940480bb1c5c20640458eae051c53f401b87e646b2001c0a71756040c00f88bb12c62344001805c8033001c04f400d8d1e1fc2003c03d00020b7c0068019002e1f54053811914860d2c41b80070036111454c85b10082296c555872900c22b5a00dc007001a006c0ee8ad68037001c00b800105be003400c8119069620dc4f58b1b13e626e45428a430036296c0e48729155616fc311803715be4cdc39c8df708e611dc2c28073062e0c541ef8328806f179c05880450685006e00085e70f89001e00b800105be003400c8119069620dc4f68bc1000e19fc38a82c701a61d5c6fc8036800f2b042d7801700020b7c006801902320d2c41b89ed14861f540538ad70036296c3948aab00ea1de40038a9880eb2b5c00b800105be003400c8119069620dc521801b14b61ca455581c9158216bc4fa899f13d62c6c4f989b913da2f04542803705760f0c1d1839f04b201ac56f85d9266e1ce48758df711723f7c58784771f7204ac0d7830e80d7099416f8681016237fc04c85130e8e1d24248401b95ae2b042d7801700020b7c006801902320d2c41b89eb186a01ac1e0827f003501ae1ab80170696000416f8a9907460e7c17f82fd00ae072c10b40618cfe1c54ad8925080ab0b7c34081ef2b2e0392020c06d261e49442349056806f1df43cf83bd01ce01ac1708fd6803717b43e2401986da06dc2869322801b00f400d80170faa029c000800d1cd6006457c883713da26a45ce8bc100822b345218a8528c62a6452d8e53057616a403894ef006e17ac56b8e1b0d0e1ef43f24041802e006c735801915f220dc4f68bc1001a000403685c505be494412583bb244e4ee411d93ad1cbe144c15a84492a4d006600680190082012661f841504d6494200cc01b1cd6003419880190336018441a40199cd60c8c00c4045a226008611d94fe801b006c3ea80a71cd60034010857d00a90086006801b1cd6005c1328001004220d44f68bc1008a08b4125875707c9011600d800d004201147358017106a27cc4dc89ed1782099428c8acd14862b5c52d8df90e5219ac683824b0eae2aac3d4930f026e031489a40459cd610541cf83a2804301b40008af3261e13c41e8940508da00841bf400d803639ac006857d106a27b44d48b9d1782005c5668a43150a0d2c022400d8002006c735801704ca01b4006883513da2f047f185ed0496009c0588716803301b400082df06ae10544f1839f00323964049400d80020b7c2c683230ace3f8c2f6913508da50140138823001a1b449dc882b0a3247b2022c1e9153215f41c48ffd057622dc7768697033a3b146ab401b807a006c3ea80a700020b7c0228107159a2a643838444808b006c1b687d5014e000416f8acd15821c1c2d783a300e20e7c7fa8a98803700f400b800105be006c0838045005a518c5668a99102603da022c00105be006c08383310336013c41a89ed1352058c016d4710685006e00b80a7005a006c2be9463159a2a645428ac11026196c38389ed05ce34c40af83ad01b90066058801880370db400082df00363fd2016c001005a15f4027883513da27cc5ce89b9159a01244a0804515ad013e1b6800105be1bac9268e2f03c212a489c403383520ba2016c415003717b48894019848629a434791130f02200200bc03d06d2000416f83b300320bfc02b8f4729d6005c00d81bf00ea20d44f68b9d09dd006e1b4800100323d642f3809e802f00641b480011eb20b7c1d982ff054656342328f4729d6029c3ea87911712005c118803300aa006400083b305be3d1c00b803306d23d6417f82a32b1a11943c88b89004a0bf40c594eb0986112c239801b000208c416f83b305fe015c41a89ed173a2a642ab881515ae296ca518a4280370a8c1b482df07660bfc7a38f59004a0bf40c5958d08ca130c225909107f612f424a4019807a2b3400c802d0002013c16494eb153216a463083ff054a006a01bc45d135207243358f1b1b760a7c23b90c4803700dc00d402d805a00f2018cb9d17820a62016c01919ea0004a758a99014e00b40c185a9054a2b32016c01919ea0004a7580750ca227b44d4816300320004a75804f00ea19444f989b912b227b44d48a99005a19bc04180311555020e1b483b30b7e188c1a181b3057e))) (q (q (ReplayFast.packedGroup 6 0x191a007c0010066003c00380510faa000c18f923513d62b5c0178639186a27cc4dc895911560134031c0031486289c06c8aaa805f001c001831f246a27d44cf82f1005e2b34560866b0eea0e02028c2df0bda02c488994ff072e24ec36082fd064220a2007c033001e00fe2db803f00020b7c4178f3f1c7e0ad2007c033000e003c01fc00700060dec18f800105be0bc41c28757073e20346fa8e5f12761b02007c265000200fc16f882f1e7e192c71f93d52302003c0748e1b25421464401817d0a1618d201fc5ed0162444c0fd94fe8067001c0018001005639cc1ff803f05e20e143ab8033000639cc91a8a4300020df41788acd0eea4a7408089f5133e238c4f989b900a2191437c8a27093e0292028c109143500fe0008007000600ac73982f10eae00b4019c42b02cd00b600186b480570ecc1fd893b0435007e29f800106fa20d401883a31aae27b41d683ab173a2f044a59041045a138400f88a312c623a409384350055001e00380328013014441a4007800e00240d14005800a12ec09340098012000c01683f9007d01464f68bc11ec208b2016c7330012001c00187d5005a01449d189ed173a2f0454c853f20ee08b412c8fd1006232bc15d84e104da43a2028c02d000e000416f83551fa220d44f68b9d17823ad454c402d8faa0004004800703ea000c16f80b1005a18dc41a89ed13d627dc4d48b9d17822c6c457805101be2a645668ad7144e2a145608a5b1ffa19ac89e82bb0746055445d88bf073e026c49183970a720f54154405185be0d544178453130e074401a4009800e000c004827d00a2017e0d0883480a300040248003000e002413e8a9907fe0b7c41a89eb186a00c4027809f01820d0c043933d076900c641a89ed178200c4116404f8002000c13e83b3016210b497d829080130024019ce59000e000c1168a0317ca0ae441a400980020024019804180060102024c3e9048210da019c00715320ffc0018033072600c629f800106fa20d41d18d5713da09642708030806700040058f60801346141ed83e72a4613c424c40078012001c01940098012000416f80070ac617b42fb8af3003303fc41a4009800e000c00c8007000600040208063105e0f9c00482090b81010658683c28067000c00cc3f90785005e06f83c280130ecc1f3814d0b8d001e7b08e590eae000c003800900660fe2004c0030002002400b80de800f2b5c003883713e626e44f58c35003200cc542800315562b3451385a10cd62dfc2b982f304022c3c23e905e8067396400094710eae000c16f83b306ce0b141ac856300c617bc4068811018e118c262817708961a7c6e492fb0432006e6f48c2280333964003875700122b5c0008e59106e27d44cf88e313e626e4a38855100062a145668a270eee1dd43358385075a080445d88d10fd616cc0aa87cb00be19141ba8064802f0b7c1aa80331b1620bc325868d101a0ccc76f838c80130004a38800305be0ecc1b382c506b2158c2f7880d1022362c6ff8463098a07cc24c933d002a109c7218224800f39647b0800128e21032001c03d002e001c00082df0082014400186eb0032012400d80090cfe4254128821e8013006c02480190011012600186eb00a2001c00082df013219fc84a81be8037000c028800719ea10640df401980060064003800105be041c0df4003802e000c00d806d009e0f4c5388049149101b600d80030032005c00082df020e0282027c01b0006010400b8a73149601261a083c28037000c020804915320f4c555400380a2006400b80010eae02cc00d80990da62be441b89ed1782252c036801715f2013c0208aab0a8a1dcc3b8875b1532164c001907680db01b4928802520ad006e3ab8051000e0004254882d00364fac7b086d70f89013e02780731aaa02ca039c04f002e01cc57c83c30166010400c8989000e005c0278073043e27b44fb88af17822be400080510c72029c3ab87710ee62a1452193eb05760aac2f381471146444c08d80eb11e234ac0ac8d6e80e701446be800100a220b400d8357009e010400b800705be011403a8acd15561c2c2c989ed012626a45ce839f23ba41fa027c05100020b7c1b6851d009e5194059404f809e005c039808c80eb079400c407380a2000416f836d0a3a0262027c05100020b7c1b6851d003226240208007009e4b940cd83f3106a0114128405180e62a64040807500a2010400b83d3254a0f0a039c08100ea014400c801700e616c40504073810201d4028804900e50206040801900020b7c083807500a201047a3839f0336024a040c0b30032000416f810700ea01045558a99251627b44f989a912b226e4566816f15ad01d6003910c80a30104028801700ea02cc5428ad714b62a641ae8aaa80eb014403a809900021f1426b8081016e1d6c3b98041015e005c54c834b15564a2c1c28593015502de0208007014e08f40a54081800202643e285e70031014603a80990082006400380170b622be434a80810eb611bc0289250810301040038017147a2b4452a820b154901d604c87570082001c00082df06da0fdc0db8f590a1a46ec35c819b00ae113423284e5106a56344f689f3221e2e744dc8727203e1562024c0490031010600082df00ea51d4003910d000e006403a81d90102005c02080a195f20f0a020c0810002006403a8041002e) (ReplayFast.packedGroup 6 0x41c781ef2b2e00741cf8384801720dc4f58c351636001c0008deb002e1544005800f0b5a00340108ad714862b7c5558a5b1dee07240a2804a804300041d980030b4e0352006c0010faa0ffc00b8837000e37ac005800f0b5a15441d989f3137222ac00182df001a2b5c5218adf14b60be40e493370e7206642f28205060637b402b807917d900361a981308017005c00083b307fe1f54003800d004202c400585f125f61a7a010c83713da2f045ce800106fa14fc83b8071078632bc39084e12539005e00380011bd61f5441b89eb186a27cc4dc89591156005c54c800f005600bc010803100c62b5a018c9eb186a211c5558d3714b5008600080071bd6008454c802b005e003c00b81f7006100be06b869f2a362ecc030402b800e008454c80170faa05b4015802e8063290c5608011106e27d4471899f13e626e44f68bc1079e2b5c0428ade805f2b0400380011bd620dc1ff800f000627cc4dc88ab15ae290c56f82f914b600440e493370bb217941e7889f1ee100ae0008deb001e0ecc16f821b06a603544178a430332015c5e840219532001c01080011bd6006c013c00100920ecc001821b06a60f9c97d818521660cba010c0070efa000c0008deb07660e3c0f79597003b0be40cc86090f2a4caa00dc69f00a9005e2da800f8006289a006c0030572000c0b686b4801314fc3904007807a000c00682b9106a27b45e0824b0006003415c87330066000c00682b9106a27b45e0822d001e005c001800900360dec18f800700020b7c3ab8045217203ac1c2839f1cbe387c11d82ff0922045c3d2401b8002153400340178006001c00682b9106a27b45e08016803300041d98003105a0d4c242400f8006003415c883513da2f041258003001a0ae43998033001a000c15c883513da2f041168001000e007400c80030012003415c883513da2f04007801b01be0b7c3ab8045217203ac1c2839f1cbe387c1cb823b092204f41a184c7099e3afc11f401d8d0e0b7c0d481db032d006e001800105be0d5441692e125ca05d485983f3245a4f7400d82d3073e1d7c182401b83c2000497283f30d0e023c9768f8b23ce08b200cc003000e003415c883513da2f041ff8a990062092c00bc00101521ffa007c003001a0ae441a89ed1782092c001800f0012003415c87330066000c15c883513da2f0411680071056000c15c800105be020c02285d101d618bc1d18587073e04f41cb400f8006003415c883513da26a40b18001001a000c00382b907fe2a64018800f00121ffc00e8446801f001c4158003001a0ae441a89ed1352000416f835503c22bd422980350dce058a006c017001a39640018001001e005c0068e590006009a00bc00d1cb2001c00180190036005c00680190006000416f8367101608cc4f6401b8006000416f8355105a4b84972817507e648b49ea940705fe0e7c04980fd15e500660068e59000e000c0008019002e0b7c1d9836706b2158c6bf82ff27aa118c24584e708950066003882b0012000416f835515ea114c01a8735013d003600380030032006c006801f80020b7c0458687000620b4072824303ce0c4c034857b05ea03ea00cc001000e000c00c801b003e153400b401f85be17dc2b1401b80123d8200cc09f0013006c0018009057209e441a4009803639640048003004e006c003800300020b7c00c801500561c742db8883056a076c34581a724a1006600f801b1cb2000c35a8018803f001c00d800300020084015401b80061ccc00f82b90066006a011c3ad0709006e00d8003000e007c15c883513da2f0400086870f7a2b9c004834304ca0494116401f8002001c34387bd15ce0024001801b003e0dec017800306f6000416f874d07ae1b2c0dd93d5098a445200fc2df01161a1c41680e504ba335200dc15f000d00260018009057220d44f68bc104961ccc0018009057220d44f58c3500022a6400f800b009d002600180090046006c015c1a11015006e003801b1cb2000c021800c80470024016805e804320ac16f951b028603cc344873100b9006e00083b300060b7c38e8563058a088c0118133267a223c00d83968013000400380030d0e1ef41a4802b1ce6111c573809707ae4cf42f7806f06f1001e0048e59000e000c0108027863e0f0a010c001001239640038003001f00ac006ce73078500260018733144e00240068a990b5a007a006c0090006003c5138007001a0c7c542923513da27cc4f589f71352357c61a88af00422aac2d0857314862b3456b8f6115ca0aac792915302a631b47e688b88043003c006803f007500360078007000600040158e73025900260078003144e003454c85ad00110036007800d131200ea006c001000e0b7c1d9802b008217b43ab8fe3004e0ed411d933d001a360a007c00f009a0084001827d000e2a645218acd15ae289c0868aab25a2312485a866b08be115c02d805913da27cc4f590c5135222ac4dc8c350d363bac8548b7f04022c3a010c0010162008403280010162000c026800707664bec58a8e7307aa48d44f58a5b14862b5c5138aab16360724131404d801e1ccc026800101620144010c34307760082028c05100cb001c001831f246a27b45e0800f1532290c5668ad7144e2b04542866b25920aec0e0826c80a300040058733001e013600182b90067007c54c402f8f02)) (q (ReplayFast.packedGroup 6 0xfec01390b31c92061a004c005000e000c00080170219001641b89ed178200140238009001a000c41b8007001613a44f68b9d15320f0c6578757045d00260058007001a001441b89ed17822b7c0048adf0002024400784591555004616f8053076620b41a983e7224e035410d802517ae53340d892cf27ba091c2128399025e03c2007c715058e1faa006c005000620dc4fa88e3000e002c27489f7115e27ac61a89f31abe27b45e0800105be51d40078a2715be2aac542800d15323bdc15d801115ca4fac70286430afe0e7c01681490252431c205805705561eecab98a428023003c542883713da2f040068a990576002c003800105be51d477b8aab000a2b7c0018a2713ea238c274867f13ee22bc4f58c35163626fc38a8d7d069a296c015956900fa414486488cd0c3e3ed41ee898f131a205c0d79175056610ec1408228801f002c003800105be51d40028003106e13a44f988ab13da2f045ce837d07fe014c5138adf1556290c0068a99077e003c5728e0506ca095c1d7400f9532000416f9475155619fc38a834d03ba2b02006c00b000e001456f883713da2f0407780099a7e2b92002c003106e001c00584e913d630d44f6894b17822e74000837d0e6602545138aab001e15140048a850046003454c907707a6410465783ab03aa016445b829311ce257c07c8004801b02545558003144e000400f802f14b60dec84d80250fd500260078007001602545558003144e000441b89eb186a2c6c4f68bc106fa0ffc00c8031001a2b04572815300222a6483b83d300124a72008c0951556000c51380010032296c03e854509d255a416f8053148600441ea847504c62cec0e281af1875003e003800b012a2aac0018a27106e27d447184e913ee22bc4f58c3513da2f04000800f003a00cc6be8a8500762b9477b8a5b2ad20ab4015863905760d9403e88b7219200a2019c00100060b7c00f802f06f6009420083bd00de1eea017c09d0eae1b4a00ec67f0e2a309c3be803704ca0482008c2df076a4942007c001088e1ffa006c2df00a619fc07087150efa1ef40f68f430ffe1d343718e21160e09c2005c00d0016027c007883713da2f045ce80070006000416f801d005e00cc0088a988067002c04f80070006000403f9251036e0eec3c48ed70c124464995402f80162b940008007001e027c00e815314b62b5c41b89f3115627b45e08b9d06fa0ffc6f58a4300fe072454c8fd1079a0a6200ec68105be120c1a183bb04760a2433c400f8016003c044800f000600cca21883713da2e742a8800b13d630d44a58bc1000e00041be8733003a2b5c513809f15563bdc5728a85233e0d9415688b711ce257c017904116fe32bc0568126805f001c00085e7005e0fc41f987e1006900be88982df005d00ce007800b0112003c005883713d630d44f989b9000e000c00e803b150a2b5c5138a9915562b944c485a10a8a2dfc2b982ad0046054c45b88b91176230c63690a117de228403b9288805f34ac1ca80e722b500760008deb004d003e0038039001b0a9c005c83713ee22bc4fa88e3000e000c005800d0aa2003ca21801d005e2b5c5138adf15563bdc5428a5b0056012a017c01d001a000c007883713da002c4fb88af13d630d44f989b91782001c56b8a2715be2aac542919f16ea00cc017802c80674cdc39e82d5148500be0018a2700f63d3200ec007184e1ccc0068003001e510c41b89ed0aa2002c3ea89eb186a27cc4dc895911562f040008ad7144e2a148cf801d0c72018c01b401d8006289c41b89f7115e27b45ce80070d262b049b48155078613841e490e8801f00342a8800b106e27dc45789f511c627cc4dc89ed137e2f040038003001e2b5c5138fd115be2a14339919f003a296c5ff829f005600b43da8b991be613f423f8e47045100b646182b3078500ae001800105be05241ef833f0056102200ec00d106e27b45e0800b000e003c5428003144e467c56f8ad70ce615447e88b9d00020df4183801d0a7e41041e1833d20f60164875835511e6290c0bd817f258500ae1cf80570f75007641782df1b163cf434194270e624604033879f003606d417b87b0803732143c1400f8aa227b45e08b9d0006000416f8039001e004683b839f0f76015c7e89040801f1df43408dff016200dc03587470922139c889400d953200040038017001e003400587d5106e27cc4dc89591156000c56b8a2714862b7c5558a850b422dd4008847d0aee1102008c83713e626e45ba85a1266e27dc45781550bb20f24008847d079e15dc462400f801a002c41b89f5133e238c4f989b913da2f0400380030002003c54c8017003a0dec0129251005a006a012c0250372445200ec00b106e27d44718007000600044c486b5002e0dec5138a4315822a1417c81550022066405a80570fe9005e0db8723051e0d8c3cf806f2809003e0068a99000e000c00083b905ca005c0078003106e27d4471800b133e27cc4dc89ed1782006e56b8a2714862b7c5608a850046021200bc003000200b4007c5fb0f3e49442fb81b9280a4464166400d800e0004613800d1532006c0068007184e002c3ea883713d630d44f989b912b222ac000873f150a003c56b80170c72018a00bc003144e2b0455581550271003e05880370be217b41328407220e0fcc950400d9532001c3be8c270006) (ReplayFast.packedGroup 4 0x3240008119000900060038003000200242748deb083206dc3698d5120f2113427989ed280a2e7402b800b012a52aa005c001036e001c3698d5109e65014001801504d1002600484970009002600480070cfe001437581b716c600043698791280a005c00189c1077a309c16381ab0b0100260518004800f00f4003910d0009001e00382310009001e004800b000e000c00082df001a0ae4007853f0022037c83c8bab13da015c5e08c7b0f750046006800b001e14fc003800305720024ab9805707f22eaa007c0050df62a3a006c007036e002c00286eb00060004006800f0bce444ca02911903d5003600286eb00021b94341800c801f000c0058637000e06dc00480050dd6000416f907913da2e745e08a990e5a0e7c18184a303d5002e002910d000e00140008017046100260038005000237ac1184007a49a001601e8009000a001c001800b07f1003691f83bd0f3e006a005c003000237ac0108e728013001419d80070006000416f80090016003428e8e73063e007c008400d8012001419d800700060004006831f01be06dcab9911500de004a006c005000e000c0008deb0219002e0038003000200346f5800b0f3639ca006c33b000e000c000831f036e17b488a400b80020cec00182df076637ac61282ff1ce62ecc1f38d8b25f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u46 := (R u110 Z2329 110)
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
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2904,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z3875,Z973,Z973⟩,Z1589,(R u110 Z2372 110)⟩,⟨⟨Z493,Z3303,Z493,Z493⟩,⟨(R u7 Z1129 7),Z4099,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1760,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z647 6),Z3496,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u90 Z1319 90) u122 122),(R u7 Z1976 7),Z2658⟩,⟨⟨(R u1 Z808 1),Z3721,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1434,Z2216,Z2782⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2943 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4028,Z1000,Z1000⟩,Z1628,(R Z2408 u63 63)⟩,⟨⟨(R Z524 u67 67),Z3321,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1170,Z4126,Z1170,Z1170⟩,(R u36 Z1808 36),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3547,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1355,(R u36 Z2016 36),Z2684⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3763,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1483,Z2233,Z2802⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3085,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z4046,Z1045,Z1045⟩,(R u65 Z1673 65),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z564,Z3380,Z564,Z564⟩,⟨Z1202,(R (R Z4146 u63 63) u127 127),Z1202,Z1202⟩,Z1881,Z2613⟩,⟨⟨(R u71 Z732 71),Z3614,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1382,(R u57 Z2072 57),Z2729⟩,⟨⟨Z900,Z3805,Z900,Z900⟩,Z1516,Z2259,Z2836⟩⟩,⟨⟨⟨Z448,(R u57 Z3123 57),Z448,Z448⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1718 u2 2),(R u110 Z2476 110)⟩,⟨⟨Z610,Z3436,Z610,Z610⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4162,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R u6 Z1924 6),Z2642⟩,⟨⟨Z771,Z3665,Z771,Z771⟩,Z1409,(R u110 Z2156 110),Z2758⟩,⟨⟨Z933,Z3837,Z933,Z933⟩,Z1545,(R u110 Z2311 110),Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z3879,Z978,Z978⟩,(R Z1610 u64 64),(R u110 Z2378 110)⟩,⟨⟨Z501,Z3307,Z501,Z501⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z664 70),Z3509,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1330,(R u71 Z1991 71),Z2662⟩,⟨⟨(R u65 Z826 65),Z3735,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1453,(R Z2220 u105 105),Z2786⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z3029 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4033,Z1004,Z1004⟩,Z1636,Z2413⟩,⟨⟨Z529,Z3333,Z529,Z529⟩,⟨Z1178,Z4130,Z1178,Z1178⟩,(R u36 Z1820 36),Z2577⟩,⟨⟨(R u7 Z703 7),Z3572,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1360,(R u36 Z2023 36),(R Z2694 u100 100)⟩,⟨⟨(R u90 Z873 90),Z3776,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1491,(R u36 Z2237 36),Z2806⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3096,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z4066,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1685 65),(R u110 Z2463 110)⟩,⟨⟨Z575,Z3386,Z575,Z575⟩,⟨(R Z1212 u72 72),Z4150,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1889,(R Z2619 u59 59)⟩,⟨⟨Z745,Z3619,Z745,Z745⟩,Z1392,(R u57 Z2080 57),Z2742⟩,⟨⟨Z907,Z3820,Z907,Z907⟩,(R u90 Z1520 90),Z2268,Z2845⟩⟩,⟨⟨⟨(R u90 Z457 90),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,Z2488⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,⟨(R u121 Z1258 121),(R (R Z4166 u63 63) u127 127),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1941 70),Z2646⟩,⟨⟨Z781,Z3696,Z781,Z781⟩,(R u90 Z1413 90),Z2170,Z2762⟩,⟨⟨Z942,Z3854,Z942,Z942⟩,Z1562,(R u110 Z2358 110),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R u57 Z2924 57),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z986,Z4018,Z986,Z986⟩,Z1615,Z2383⟩,⟨⟨Z507,(R Z3311 u127 127),Z507,Z507⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1795 u67 67) u100 100),Z2537⟩,⟨⟨(R u70 Z673 70),Z3515,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1344 u59 59),(R u71 Z1999 71),(R u36 Z2666 36)⟩,⟨⟨(R u65 Z834 65),Z3754,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1468,(R u36 Z2225 36),Z2791⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3050 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4038,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,(R Z2429 u127 127)⟩,⟨⟨Z551,Z3341,Z551,Z551⟩,⟨(R Z1187 u8 8),Z4138,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1852,Z2586⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1370,Z2040,(R Z2699 u100 100)⟩,⟨⟨(R u90 Z880 90),Z3783,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1506 u26 26),(R u36 Z2241 36),Z2812⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z3100 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z4071,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1696 36),Z2468⟩,⟨⟨Z579,Z3415,Z579,Z579⟩,⟨(R u57 Z1229 57),Z4154,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),Z2626⟩,⟨⟨Z752,Z3645,Z752,Z752⟩,(R Z1396 u26 26),Z2117,(R Z2750 u125 125)⟩,⟨⟨(R Z919 u3 3),Z3826,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u90 Z1526 90),(R Z2275 u100 100),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1105,Z4091,Z1105,Z1105⟩,(R (R Z1745 u66 66) u100 100),(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),Z3472,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1300 90),(R u110 (R u70 Z1949 70) 110),(R u36 Z2650 36)⟩,⟨⟨(R Z789 u72 72),Z3708,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u90 Z1417 90),Z2192,Z2767⟩,⟨⟨(R Z949 u67 67),Z3861,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1571,(R u110 Z2362 110),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u57 Z2928 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4023,Z990,Z990⟩,Z1622,Z2389⟩,⟨⟨Z516,Z3317,Z516,Z516⟩,⟨(R u71 Z1156 71),(R (R Z4122 u63 63) u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1802 36),(R Z2562 u58 58)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3533,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1348 u59 59),(R u71 Z2004 71),Z2677⟩,⟨⟨Z845,Z3759,Z845,Z845⟩,(R Z1478 u125 125),Z2229,Z2796⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,(R u1 Z1650 1),Z2435⟩,⟨⟨Z555,Z3373,Z555,Z555⟩,⟨Z1194,Z4142,Z1194,Z1194⟩,(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3591,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1374,(R (R Z2060 u72 72) u100 100),Z2706⟩,⟨⟨(R u90 Z889 90),Z3789,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1511,Z2252,(R Z2830 u63 63)⟩⟩,⟨⟨⟨Z425,(R u57 Z3110 57),Z425,Z425⟩,⟨(R u6 Z1077 6),Z4075,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1704 36),(R u110 Z2472 110)⟩,⟨⟨Z599,Z3427,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4158,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2638⟩,⟨⟨(R Z761 u8 8),Z3656,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u90 Z1405 90),(R Z2141 u58 58),Z2754⟩,⟨⟨Z926,Z3830,Z926,Z926⟩,Z1536,(R Z2300 u46 46),Z2863⟩⟩,⟨⟨⟨Z480,(R u110 Z3204 110),Z480,Z480⟩,⟨(R u7 Z1118 7),Z4095,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1751 36),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z635 6),Z3486,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1309 90),(R u7 Z1967 7),Z2654⟩,⟨⟨(R u1 Z798 1),Z3715,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1421,Z2201,Z2776⟩,⟨⟨Z954,Z3866,Z954,Z954⟩,(R Z1584 u127 127),(R u110 Z2367 110),Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z975,Z3876,Z975,Z975⟩,Z1595,(R u110 Z2374 110)⟩,⟨⟨(R Z495 u3 3),Z3304,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1130 7),Z4100,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1763,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z650 6),Z3500,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u90 Z1320 90) u122 122),(R u7 Z1977 7),(R u36 Z2659 36)⟩,⟨⟨Z814,Z3722,Z814,Z814⟩,Z1442,(R Z2217 u105 105),Z2783⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4029,Z1001,Z1001⟩,Z1629,Z2409⟩,⟨⟨(R Z525 u67 67),Z3323,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1172,Z4127,Z1172,Z1172⟩,(R u36 Z1809 36),Z2568⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1356,(R u36 Z2017 36),Z2686⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z3764,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,Z1484,(R u36 Z2234 36),Z2803⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3086,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,(R (R Z4047 u63 63) u127 127),Z1048,Z1048⟩,(R u65 Z1676 65),(R Z2460 u64 64)⟩,⟨⟨Z568,Z3382,Z568,Z568⟩,⟨Z1204,Z4147,Z1204,Z1204⟩,Z1883,(R Z2615 u59 59)⟩,⟨⟨Z735,Z3615,Z735,Z735⟩,Z1383,(R u57 Z2074 57),Z2730⟩,⟨⟨Z902,Z3810,Z902,Z902⟩,Z1517,Z2261,Z2838⟩⟩,⟨⟨⟨(R u90 Z450 90),(R u57 Z3124 57),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R u110 Z2477 110)⟩,⟨⟨Z612,Z3437,Z612,Z612⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4163,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,(R u70 Z1935 70),Z2643⟩,⟨⟨Z775,Z3670,Z775,Z775⟩,Z1410,Z2158,Z2759⟩,⟨⟨Z935,Z3839,Z935,Z935⟩,Z1546,(R (R Z2328 u105 105) u125 125),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z3881,Z981,Z981⟩,(R Z1612 u64 64),(R u110 Z2379 110)⟩,⟨⟨Z503,Z3308,Z503,Z503⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z667 70),Z3510,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1336,(R u71 Z1993 71),(R u36 Z2663 36)⟩,⟨⟨(R u65 Z828 65),Z3739,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,(R Z2222 u105 105),Z2787⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z3039 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4034,Z1013,Z1013⟩,Z1637,Z2415⟩,⟨⟨Z535,Z3335,Z535,Z535⟩,⟨Z1181,(R (R Z4131 u63 63) u127 127),Z1181,Z1181⟩,(R u36 Z1823 36),Z2579⟩,⟨⟨(R u7 Z704 7),Z3574,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1365,Z2025,(R Z2696 u100 100)⟩,⟨⟨Z875,Z3778,Z875,Z875⟩,Z1496,(R u36 Z2238 36),Z2807⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3097,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4067,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1687 u105 105),(R u110 Z2464 110)⟩,⟨⟨Z576,Z3388,Z576,Z576⟩,⟨(R Z1213 u72 72),Z4151,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1890,Z2623⟩,⟨⟨Z746,Z3620,Z746,Z746⟩,Z1393,(R u57 Z2081 57),Z2745⟩,⟨⟨Z911,Z3823,Z911,Z911⟩,Z1522,(R Z2270 u100 100),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u90 Z459 90),(R (R Z3180 u58 58) u64 64),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1741 u66 66) u100 100),(R u57 Z2490 57)⟩,⟨⟨Z622,Z3454,Z622,Z622⟩,⟨(R u121 Z1260 121),(R (R Z4167 u63 63) u127 127),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨Z784,Z3697,Z784,Z784⟩,(R u90 Z1414 90),Z2185,Z2764⟩,⟨⟨(R Z945 u67 67),Z3858,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1563,(R u110 Z2359 110),Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z2925 57),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z987,Z4019,Z987,Z987⟩,Z1617,Z2384⟩,⟨⟨Z510,(R Z3313 u127 127),Z510,Z510⟩,⟨(R u71 Z1152 71),Z4119,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1796 u67 67) u100 100),Z2541⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3522,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1345 u59 59),(R u71 Z2000 71),(R u36 Z2667 36)⟩,⟨⟨(R u65 Z835 65),Z3756,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1471,Z2226,Z2792⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3052,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4039,Z1032,Z1032⟩,(R u1 Z1644 1),(R Z2431 u127 127)⟩,⟨⟨Z552,Z3351,Z552,Z552⟩,⟨Z1190,(R (R Z4139 u63 63) u127 127),Z1190,Z1190⟩,Z1860,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1371,Z2045,Z2700⟩,⟨⟨(R u90 Z882 90),Z3784,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u90 Z1508 90),Z2242,Z2813⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3101 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4072,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,Z2469⟩,⟨⟨Z580,Z3417,Z580,Z580⟩,⟨(R u57 Z1231 57),Z4155,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2627⟩,⟨⟨Z755,Z3652,Z755,Z755⟩,(R u90 Z1402 90),Z2126,(R Z2751 u125 125)⟩,⟨⟨(R Z921 u3 3),Z3827,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1531,Z2276,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z474,(R u110 Z3198 110),Z474,Z474⟩,⟨Z1110,Z4092,Z1110,Z1110⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨(R Z630 u69 69),Z3477,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1303 90),(R u70 Z1950 70),Z2651⟩,⟨⟨(R Z791 u72 72),Z3710,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1418,(R Z2193 u59 59),Z2768⟩,⟨⟨(R Z950 u67 67),Z3862,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1572,(R u110 Z2363 110),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4024,Z992,Z992⟩,Z1623,Z2393⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨Z1158,Z4123,Z1158,Z1158⟩,(R u36 Z1803 36),(R Z2563 u58 58)⟩,⟨⟨Z686,Z3539,Z686,Z686⟩,Z1350,Z2005,Z2678⟩,⟨⟨Z846,Z3760,Z846,Z846⟩,(R Z1479 u125 125),Z2230,Z2797⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3076 u58 58) u59 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,(R u1 Z1653 1),Z2444⟩,⟨⟨Z556,Z3375,Z556,Z556⟩,⟨Z1196,Z4143,Z1196,Z1196⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3602,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1375,(R (R Z2063 u72 72) u100 100),Z2721⟩,⟨⟨(R Z894 u66 66),Z3791,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u90 Z1512 90),Z2253,(R Z2832 u63 63)⟩⟩,⟨⟨⟨Z434,(R u57 Z3111 57),Z434,Z434⟩,⟨Z1079,(R (R Z4076 u63 63) u127 127),Z1079,Z1079⟩,(R u36 Z1705 36),(R u110 Z2473 110)⟩,⟨⟨(R Z601 u5 5),Z3432,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1237 u26 26),Z4159,(R Z1237 u26 26),(R Z1237 u26 26)⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨(R Z763 u8 8),Z3658,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1406,(R (R Z2142 u46 46) u58 58),Z2755⟩,⟨⟨Z928,Z3831,Z928,Z928⟩,Z1537,(R Z2301 u46 46),Z2869⟩⟩,⟨⟨⟨Z481,(R (R Z3206 u122 122) u125 125),Z481,Z481⟩,⟨(R u7 Z1120 7),Z4096,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1752 36),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z638 6),Z3488,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u90 Z1312 90),(R u7 Z1968 7),(R u36 Z2655 36)⟩,⟨⟨(R u1 Z800 1),Z3716,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1426,Z2203,Z2777⟩,⟨⟨Z957,Z3868,Z957,Z957⟩,(R Z1585 u127 127),(R u110 Z2368 110),Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2907,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z3877,Z976,Z976⟩,Z1604,(R u110 Z2376 110)⟩,⟨⟨(R Z496 u3 3),Z3305,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1132,(R (R Z4101 u63 63) u127 127),Z1132,Z1132⟩,(R Z1772 u3 3),(R u121 Z2523 121)⟩,⟨⟨(R Z656 u46 46),Z3501,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R u90 Z1321 90) u122 122),(R u7 Z1978 7),Z2660⟩,⟨⟨(R u65 Z821 65),Z3724,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1450,(R Z2218 u105 105),Z2784⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3027 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4030,Z1002,Z1002⟩,Z1634,Z2410⟩,⟨⟨(R Z526 u67 67),Z3328,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1174,Z4128,Z1174,Z1174⟩,(R u36 Z1810 36),Z2570⟩,⟨⟨(R u7 Z697 7),Z3557,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1357,Z2019,Z2688⟩,⟨⟨(R (R Z871 u2 2) u26 26),Z3769,(R (R Z871 u2 2) u26 26),(R (R Z871 u2 2) u26 26)⟩,Z1485,Z2235,Z2804⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3087,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z4063,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z569,Z3384,Z569,Z569⟩,⟨Z1207,Z4148,Z1207,Z1207⟩,Z1884,(R Z2616 u59 59)⟩,⟨⟨Z739,Z3616,Z739,Z739⟩,Z1384,(R u57 Z2076 57),Z2733⟩,⟨⟨Z903,Z3811,Z903,Z903⟩,(R u90 Z1518 90),Z2262,Z2839⟩⟩,⟨⟨⟨Z451,Z3158,Z451,Z451⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2479⟩,⟨⟨Z613,Z3439,Z613,Z613⟩,⟨(R u121 Z1255 121),(R (R Z4164 u63 63) u127 127),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1938 70),Z2644⟩,⟨⟨Z777,Z3689,Z777,Z777⟩,Z1411,(R u110 Z2161 110),Z2760⟩,⟨⟨Z937,Z3840,Z937,Z937⟩,(R Z1560 u63 63),(R u110 Z2356 110),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,Z4015,Z982,Z982⟩,(R Z1613 u64 64),(R u110 Z2381 110)⟩,⟨⟨Z504,Z3309,Z504,Z504⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u121 Z2531 121)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3512,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1339,(R u71 Z1994 71),(R u36 Z2664 36)⟩,⟨⟨(R u65 Z830 65),Z3750,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,Z2223,Z2788⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z3040 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1019,Z4035,Z1019,Z1019⟩,Z1638,Z2419⟩,⟨⟨Z538,Z3337,Z538,Z538⟩,⟨(R Z1184 u8 8),Z4133,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u36 Z1824 36),Z2580⟩,⟨⟨(R u7 Z706 7),Z3575,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1366,(R u36 Z2028 36),(R Z2697 u100 100)⟩,⟨⟨(R u90 Z876 90),Z3780,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1497,Z2239,Z2809⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3098,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z4069,Z1057,Z1057⟩,Z1693,(R u110 Z2465 110)⟩,⟨⟨Z577,Z3390,Z577,Z577⟩,⟨(R Z1214 u72 72),(R (R Z4152 u63 63) u127 127),(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1892,Z2624⟩,⟨⟨Z749,Z3632,Z749,Z749⟩,Z1394,(R u57 Z2083 57),(R Z2747 u125 125)⟩,⟨⟨Z913,Z3824,Z913,Z913⟩,Z1523,(R Z2271 u100 100),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u90 Z463 90),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1742 u66 66) u100 100),(R u57 Z2493 57)⟩,⟨⟨Z625,Z3469,Z625,Z625⟩,(R u121 Z1261 121),(R u110 (R u70 Z1946 70) 110),Z2648⟩,⟨⟨(R Z786 u72 72),Z3703,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u90 Z1415 90),Z2188,Z2765⟩,⟨⟨(R Z947 u67 67),Z3859,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1565,(R u110 Z2360 110),Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u57 Z2926 57),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z988,Z4021,Z988,Z988⟩,Z1618,Z2386⟩,⟨⟨Z512,(R Z3314 u127 127),Z512,Z512⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1797 u67 67) u100 100),Z2547⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1346 u59 59),(R u71 Z2002 71),Z2674⟩,⟨⟨(R u65 Z837 65),Z3757,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1476 u125 125),Z2227,Z2793⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3073 u58 58) u59 59) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1034,Z4040,Z1034,Z1034⟩,(R u1 Z1647 1),(R Z2432 u127 127)⟩,⟨⟨Z553,Z3353,Z553,Z553⟩,⟨Z1191,Z4140,Z1191,Z1191⟩,Z1866,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3582,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1372,Z2051,Z2701⟩,⟨⟨Z884,Z3786,Z884,Z884⟩,Z1509,(R u36 Z2243 36),Z2818⟩⟩,⟨⟨⟨(R Z417 u105 105),(R Z3102 u122 122),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1073 6),Z4073,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,Z2470⟩,⟨⟨Z584,Z3424,Z584,Z584⟩,⟨(R u57 Z1232 57),Z4156,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1902 u69 69),Z2629⟩,⟨⟨Z758,Z3653,Z758,Z758⟩,(R u90 Z1403 90),(R (R Z2138 u46 46) u58 58),(R Z2752 u125 125)⟩,⟨⟨(R Z924 u3 3),Z3828,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1534,(R Z2297 u46 46),Z2859⟩⟩,⟨⟨⟨Z477,Z3199,Z477,Z477⟩,⟨(R u7 Z1113 7),Z4093,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u36 Z1748 36),(R u57 Z2502 57)⟩,⟨⟨(R Z631 u69 69),Z3479,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1306 90),(R u110 (R u70 Z1951 70) 110),Z2652⟩,⟨⟨Z792,Z3712,Z792,Z792⟩,Z1419,(R Z2194 u59 59),Z2770⟩,⟨⟨Z951,Z3863,Z951,Z951⟩,(R Z1582 u127 127),(R u110 Z2365 110),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u121 Z2936 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4025,Z998,Z998⟩,Z1624,Z2395⟩,⟨⟨(R Z521 u67 67),Z3319,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1163,Z4124,Z1163,Z1163⟩,(R u36 Z1804 36),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3545,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1353,Z2011,Z2680⟩,⟨⟨Z849,Z3761,Z849,Z849⟩,(R Z1480 u125 125),(R u36 Z2231 36),Z2800⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3078 u58 58) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,(R u1 Z1655 1),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨Z557,Z3376,Z557,Z557⟩,⟨Z1198,Z4144,Z1198,Z1198⟩,Z1879,Z2594⟩,⟨⟨(R u71 Z729 71),Z3610,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1380,(R u57 Z2067 57),Z2722⟩,⟨⟨Z898,Z3792,Z898,Z898⟩,(R u90 Z1513 90),Z2255,Z2833⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),(R u57 Z3112 57),(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1707 36),(R u110 Z2474 110)⟩,⟨⟨(R Z602 u5 5),Z3433,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4160,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u6 Z1918 6),Z2640⟩,⟨⟨Z766,Z3660,Z766,Z766⟩,Z1407,(R (R Z2143 u46 46) u58 58),Z2756⟩,⟨⟨Z929,Z3833,Z929,Z929⟩,Z1539,(R u110 Z2304 110),(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z484,Z3301,Z484,Z484⟩,⟨(R u7 Z1124 7),Z4097,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u36 Z1754 36),Z2511⟩,⟨⟨(R u6 Z641 6),Z3489,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u90 Z1317 90) u122 122),(R u7 Z1971 7),Z2656⟩,⟨⟨(R u1 Z804 1),Z3718,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1428,Z2204,Z2780⟩,⟨⟨Z962,Z3873,Z962,Z962⟩,(R Z1586 u127 127),(R u110 Z2369 110),Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2908,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z977,Z3878,Z977,Z977⟩,(R Z1609 u64 64),(R u110 Z2377 110)⟩,⟨⟨(R Z500 u3 3),Z3306,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z661 70),Z3508,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1322,(R u71 Z1988 71),(R u36 Z2661 36)⟩,⟨⟨(R u65 Z824 65),Z3733,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1451,(R Z2219 u105 105),Z2785⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z3028 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1003,(R (R Z4031 u63 63) u127 127),Z1003,Z1003⟩,Z1635,Z2412⟩,⟨⟨Z527,Z3331,Z527,Z527⟩,⟨Z1176,Z4129,Z1176,Z1176⟩,(R u36 Z1812 36),Z2571⟩,⟨⟨(R u7 Z701 7),Z3559,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1359,(R u36 Z2022 36),Z2691⟩,⟨⟨Z872,Z3775,Z872,Z872⟩,Z1490,Z2236,Z2805⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3095,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z4064,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),(R u110 Z2462 110)⟩,⟨⟨Z574,Z3385,Z574,Z574⟩,⟨(R Z1210 u72 72),Z4149,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1886,(R Z2618 u59 59)⟩,⟨⟨Z743,Z3618,Z743,Z743⟩,Z1385,(R u57 Z2078 57),Z2736⟩,⟨⟨Z905,Z3817,Z905,Z905⟩,(R u90 Z1519 90),Z2265,Z2844⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3167,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,Z2486⟩,⟨⟨Z616,Z3441,Z616,Z616⟩,⟨(R u121 Z1257 121),Z4165,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u110 (R u70 Z1940 70) 110),Z2645⟩,⟨⟨Z778,Z3690,Z778,Z778⟩,(R u90 Z1412 90),(R (R Z2167 u105 105) u122 122),Z2761⟩,⟨⟨Z939,Z3841,Z939,Z939⟩,Z1561,(R u110 Z2357 110),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2923 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z984,Z4017,Z984,Z984⟩,Z1614,Z2382⟩,⟨⟨Z506,Z3310,Z506,Z506⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1794 u67 67) u100 100),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z670 70),Z3514,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1343,(R u71 Z1997 71),Z2665⟩,⟨⟨(R u65 Z832 65),Z3753,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1466,Z2224,Z2790⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3041 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4037,Z1022,Z1022⟩,Z1639,Z2421⟩,⟨⟨Z550,Z3339,Z550,Z550⟩,⟨(R Z1186 u8 8),Z4135,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u36 Z1825 36),Z2583⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1369,(R Z2035 u8 8),(R Z2698 u100 100)⟩,⟨⟨Z878,Z3782,Z878,Z878⟩,(R Z1502 u26 26),(R u36 Z2240 36),Z2810⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3099 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4070,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u36 Z1695 36),Z2466⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,⟨Z1216,Z4153,Z1216,Z1216⟩,Z1895,Z2625⟩,⟨⟨Z751,Z3635,Z751,Z751⟩,Z1395,Z2086,(R Z2748 u125 125)⟩,⟨⟨Z916,Z3825,Z916,Z916⟩,(R u90 Z1525 90),(R Z2274 u100 100),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u90 Z466 90),(R (R Z3183 u46 46) u58 58),(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u70 Z1103 70),(R (R Z4089 u63 63) u127 127),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1744 u66 66),(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3470,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1297 90),(R u70 Z1947 70),Z2649⟩,⟨⟨(R Z787 u72 72),Z3707,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u90 Z1416 90),(R Z2191 u59 59),Z2766⟩,⟨⟨(R Z948 u67 67),Z3860,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1566,(R u110 Z2361 110),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u57 Z2927 57),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z989,Z4022,Z989,Z989⟩,Z1620,Z2387⟩,⟨⟨Z513,(R Z3315 u127 127),Z513,Z513⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1800 36),Z2560⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3531,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R Z1347 u59 59),(R u71 Z2003 71),Z2675⟩,⟨⟨Z840,Z3758,Z840,Z840⟩,(R Z1477 u125 125),(R u36 Z2228 36),Z2794⟩⟩,⟨⟨⟨Z368,(R (R (R Z3074 u58 58) u59 59) u64 64),Z368,Z368⟩,⟨Z1035,Z4041,Z1035,Z1035⟩,(R u1 Z1649 1),(R Z2433 u127 127)⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1193,Z4141,Z1193,Z1193⟩,Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3589,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1373,(R (R Z2059 u72 72) u100 100),Z2703⟩,⟨⟨(R u90 Z886 90),Z3787,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1510,Z2250,Z2819⟩⟩,⟨⟨⟨Z421,(R Z3104 u122 122),Z421,Z421⟩,⟨(R u6 Z1074 6),Z4074,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2471⟩,⟨⟨Z590,Z3425,Z590,Z590⟩,⟨(R u57 Z1234 57),(R (R Z4157 u63 63) u127 127),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2630⟩,⟨⟨(R Z760 u8 8),Z3654,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u90 Z1404 90),(R (R Z2140 u46 46) u58 58),Z2753⟩,⟨⟨Z925,Z3829,Z925,Z925⟩,Z1535,(R Z2299 u46 46),Z2862⟩⟩,⟨⟨⟨Z478,(R u110 Z3200 110),Z478,Z478⟩,⟨(R u7 Z1116 7),Z4094,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1749 36),(R u57 Z2503 57)⟩,⟨⟨Z633,Z3483,Z633,Z633⟩,(R u90 Z1307 90),(R u7 Z1965 7),(R u36 Z2653 36)⟩,⟨⟨(R u1 Z795 1),Z3713,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1420,(R Z2195 u59 59),Z2771⟩,⟨⟨Z952,Z3864,Z952,Z952⟩,(R Z1583 u127 127),(R u110 Z2366 110),Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z2938 121),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z999,Z4027,Z999,Z999⟩,Z1626,(R Z2406 u63 63)⟩,⟨⟨(R Z522 u67 67),Z3320,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1168,Z4125,Z1168,Z1168⟩,(R u36 Z1806 36),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1354,Z2013,Z2682⟩,⟨⟨Z858,Z3762,Z858,Z858⟩,Z1481,(R u36 Z2232 36),Z2801⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3083,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,(R u65 Z1670 65),(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z559,Z3378,Z559,Z559⟩,⟨Z1200,Z4145,Z1200,Z1200⟩,Z1880,Z2606⟩,⟨⟨(R u71 Z730 71),Z3613,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1381,(R u57 Z2070 57),Z2726⟩,⟨⟨Z899,Z3803,Z899,Z899⟩,(R u90 Z1514 90),Z2256,Z2835⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),(R u57 Z3122 57),(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u110 Z2475 110)⟩,⟨⟨Z609,Z3434,Z609,Z609⟩,⟨(R u121 (R u90 Z1249 90) 121),(R (R Z4161 u63 63) u127 127),(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u6 Z1921 6),Z2641⟩,⟨⟨Z769,Z3661,Z769,Z769⟩,Z1408,(R u110 Z2154 110),Z2757⟩,⟨⟨Z931,Z3835,Z931,Z931⟩,Z1540,(R u110 Z2306 110),(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z490,Z3302,Z490,Z490⟩,⟨(R u7 Z1127 7),Z4098,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1758,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z644 6),Z3491,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u90 Z1318 90) u122 122),(R u7 Z1973 7),(R u36 Z2657 36)⟩,⟨⟨(R u1 Z806 1),Z3719,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1431,Z2214,Z2781⟩,⟨⟨Z963,Z3874,Z963,Z963⟩,Z1587,(R u110 Z2371 110),Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
