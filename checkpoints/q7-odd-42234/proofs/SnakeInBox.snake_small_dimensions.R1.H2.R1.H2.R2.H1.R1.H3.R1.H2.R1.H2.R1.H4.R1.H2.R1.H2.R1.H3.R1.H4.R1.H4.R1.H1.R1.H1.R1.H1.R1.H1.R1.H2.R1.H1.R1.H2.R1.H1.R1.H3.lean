import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2458667 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9445818463007429755056) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 15704342533) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021045) (lf 999920078253867210)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 16107044881) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 7181459491)) (node (node (lf 100615985504407) (lf 3178809) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840787) (lf 136352327729216) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 15638257893)) (node (node (lf 4228128799) (lf 3309933) (lf 4228128799) (lf 4228128799)) (lf 106115288719541) (lf 5839151171) (lf 8855504637150434525356))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 12482723847) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 14832853149)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 128653061865496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235375299) (lf 13134568226422340206660)) (node (node (lf 88520954912905) (lf 3162439) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782372) (lf 131955623329876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 13355938164705535279146)) (node (node (lf 14966579351) (lf 3375481) (lf 14966579351) (lf 14966579351)) (lf 12953526425) (lf 121510330785941) (lf 7449960495))) (node (node (node (lf 684626317392527492) (lf 1711436585126035516) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637815433) (lf 15704342535) (lf 15637815433) (lf 15637815433)) (lf 106115691372719) (lf 6376087631)) (node (node (lf 7748434236364146507923) (lf 3195163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 138550545711156) (lf 11745452199) (lf 11745452199)) (lf 1026937276495052932) (lf 1892455)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930791) (lf 126459138850916) (lf 34638441930791) (lf 34638441930791)) (lf 7449747535) (lf 62129722712141)) (node (node (lf 7084274890716363292816) (lf 3408255) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399648923) (lf 5839167513) (lf 1974385))) (node (node (node (lf 1679517) (lf 210014103650366) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 12885426193) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238511067168) (lf 17248788641)) (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686383) (lf 12482953274) (lf 16174686383) (lf 16174686383)) (lf 4899528773) (lf 9076843046387410583718)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (lf 9076653869361651925142) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 15235113123) (lf 12482723845) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 50033349713947) (lf 132507192074449)))) (node (node (node (node (lf 1335429) (lf 203416228479026) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 16643981317) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 999919527894007962)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 5570601027) (lf 15369789635)) (node (node (lf 819742003801809030) (lf 3391803) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12148170899) (lf 14630469704) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3375473) (lf 6375596059) (lf 6375596059)) (lf 12953526455) (lf 14698586323) (lf 1957999))) (node (node (node (lf 1351813) (lf 136905775456441) (lf 1351813) (lf 1351813)) (node (lf 12416508069) (lf 589831) (lf 12416508069) (lf 12416508069)) (lf 4362592311) (lf 139103053766861)) (node (node (lf 5570224147) (lf 3244303) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 100067638165556) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 13134568226422339960868)) (node (node (lf 828746454143238280) (lf 3162443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363464596172608667668) (lf 15301640278) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 130307900137643)) (node (node (lf 35736342749209) (lf 3473785) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594008) (lf 120960574963860) (lf 132507192090855))) (node (node (node (lf 368645) (lf 139104127525053) (lf 368645) (lf 368645)) (node (lf 1044936279761125512) (lf 16643981319) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 864796144299327662) (lf 12913148743045081579550)) (node (node (lf 46732801122323) (lf 3178785) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 13208364209916567371846)) (node (node (lf 102815008776339) (lf 3490135) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 138553766936676) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 68726792478797)) (node (node (lf 6644080675) (lf 3539327) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 8120868937) (lf 62129722695761))) (node (node (node (lf 385041) (lf 141304224751809) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 14227767313) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744829) (lf 1153043565163184288)) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 128655343566906) (lf 132504104607917) (lf 132504104607917)) (lf 99135754491495030974873608) (lf 62129454243941)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 12396576851988690042896) (lf 130307900350637)) (node (node (lf 55528894341157) (lf 589829) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311925) (lf 12765561280206010400794) (lf 132507057856721)))) (node (node (node (node (lf 1597575) (lf 1859795) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 1105937) (lf 11745419427) (lf 11745419427)) (lf 139100905971885) (lf 68725718605901)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 15504007331)) (node (node (lf 1677910037) (lf 3211583) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 16107044936) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 1117024664621465828)) (node (node (lf 10805829787) (lf 3482023) (lf 10805829787) (lf 10805829787)) (lf 16711622839) (lf 14698569875) (lf 7584211047))) (node (node (node (lf 188423) (lf 140754200477880) (lf 188423) (lf 188423)) (node (lf 15637880999) (lf 704519) (lf 15637880999) (lf 15637880999)) (lf 4228341807) (lf 14832803997)) (node (node (lf 10403094675) (lf 3473683) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 32437673631771) (lf 3375437) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447573) (lf 16643981398) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 1071986469458690250)) (node (node (lf 10805829789) (lf 3375485) (lf 10805829789) (lf 10805829789)) (lf 11584834534455804051482) (lf 6376054867) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 1153060608667254972) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 860289795624386718) (lf 14967087313)) (node (node (lf 83418980732527781374738436) (lf 3227941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 126456051843126) (lf 62126769446959) (lf 62126769446959)) (lf 56630687883331) (lf 13208364209366475784230)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 138553901154406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966989007) (lf 62129722662957)) (node (node (lf 6644129827) (lf 1089553) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 1549304248150851608) (lf 13577312605488510795824))) (node (node (node (lf 385055) (lf 17249018097) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 14630469649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171361) (lf 6913040483)) (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 12885491776) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 62129454243913)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (lf 35737953558553) (lf 16174948557) (lf 132507057823949)) (node (node (lf 12148056227) (lf 704517) (lf 12148056227) (lf 12148056227)) (lf 68723570810909) (lf 122610379350171) (lf 141303419314353)))) (node (node (node (node (lf 873787397950718084) (lf 16712130791) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 12080021511) (lf 15503581351) (lf 15503581351)) (lf 9298023808194401697948) (lf 12839352759550854397980)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 10201251864) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 1876069)) (node (node (lf 84122774184073) (lf 3440961) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834789) (lf 119860995244116) (lf 33538661834789) (lf 33538661834789)) (lf 6241755211) (lf 59930565173291)) (node (node (lf 10671579287) (lf 3473779) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 6241820741) (lf 7449960551))) (node (node (node (lf 1237127) (lf 68726792364093) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 15301640199) (lf 15637815461) (lf 15637815461)) (lf 96111964126363120197550110) (lf 139103053717661)) (node (node (lf 12013723795) (lf 3277077) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 1062977070778040484)) (node (node (lf 10404224882845128286226) (lf 3342673) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828761849185206420) (lf 128657491050586) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906611405) (lf 1071985919098699946)) (node (node (lf 106113677893785) (lf 3473789) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 52232641470487) (lf 1080995317913796782))) (node (node (node (lf 1286277) (lf 25636487262) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 12214255633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738221944865) (lf 14966988961)) (node (node (lf 99516339626131) (lf 3227943) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333661712) (lf 138550679928886) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 113263053914246) (lf 131407143297191)) (node (node (lf 2214830107) (lf 3342685) (lf 2214830107) (lf 2214830107)) (node (lf 135802505322663) (lf 136355548954736) (lf 135802505322663) (lf 135802505322663)) (lf 16040714443) (lf 68726792429613)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 52233044189211) (lf 141303419363565))) (node (node (node (lf 1302673) (lf 1157563659344281792) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545776) (lf 7181492323)) (node (node (lf 47832446984211) (lf 3408183) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 125357211287616) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 66527500738633)) (node (node (lf 14832607389) (lf 3391851) (lf 14832607389) (lf 14832607389)) (lf 66524816023605) (lf 6107603027) (lf 139104127590605)) (node (node (lf 125906229436579) (lf 15301640197) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187741) (lf 122610245066955) (lf 9445818464107210014896))))) (node (node (node (node (node (lf 286739) (lf 811091) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 15704563818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021037) (lf 999920078253867162)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 16107315312) (lf 4094042157) (lf 4094042157)) (lf 1597507) (lf 106993846205060452603936802)) (node (node (lf 100615985488019) (lf 3211577) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 138551351017536) (lf 12282405043) (lf 12282405043)) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 6375612447) (lf 3342701) (lf 6375612447) (lf 6375612447)) (lf 12416639157) (lf 5839151123) (lf 9298240007368015970476))) (node (node (node (lf 565253) (lf 206716307046456) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 12483354682) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244535) (lf 121510733455565)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (lf 8338874188302428700867) (lf 13134568226422340206628)) (node (node (lf 101715631349909) (lf 3211591) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315628109) (lf 13355929156955920744490)) (node (node (lf 14966841503) (lf 3408249) (lf 14966841503) (lf 14966841503)) (lf 16711688377) (lf 117112149942421) (lf 7449927759))) (node (node (node (lf 237585) (lf 141304224653533) (lf 237585) (lf 237585)) (node (lf 828759099600830600) (lf 15704580202) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691372703) (lf 6376087583)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 61029942616103)) (node (node (lf 102814874558611) (lf 3408215) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638441930775) (lf 128658162139236) (lf 34638441930775) (lf 34638441930775)) (lf 5302214727) (lf 62129722712109)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 8120885321) (lf 62129856946281))) (node (node (node (lf 1679533) (lf 210014103650366) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 12886089792) (lf 129205167038635) (lf 129205167038635)) (lf 11806208974138999439392) (lf 140752388325584)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 119859250413626) (lf 132504104607919) (lf 132504104607919)) (lf 5436416071) (lf 9076870068535266164902)) (node (node (lf 6241361941) (lf 3342691) (lf 6241361941) (lf 6241361941)) (lf 9076626847213796245654) (lf 1712209) (lf 132507057873069)) (node (node (lf 8338730055520019054755) (lf 12483338298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 12765570287955625001034) (lf 132507192074417)))) (node (node (node (node (lf 1597573) (lf 2023651) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 16644087928) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 1810525)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 5033746499) (lf 15369789603)) (node (node (lf 819742003734659206) (lf 3440955) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 15301640264) (lf 12550856883) (lf 12550856883)) (lf 129207314768067) (lf 16175145189)) (node (node (lf 4228112407) (lf 3408241) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 14295916739) (lf 62129856929895))) (node (node (node (lf 1613957) (lf 141303956185273) (lf 1613957) (lf 1613957)) (node (lf 15637733541) (lf 1105992) (lf 15637733541) (lf 15637733541)) (lf 4362592303) (lf 139103053766813)) (node (node (lf 5570256915) (lf 3260687) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 102266661453876) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 128108474425541)) (node (node (lf 828750302635278472) (lf 3195211) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103915996995733) (lf 15435874390) (lf 103915996995733) (lf 103915996995733)) (lf 14832738507) (lf 131407411962027)) (node (node (lf 35736342732825) (lf 3539321) (lf 35736342732825) (lf 35736342732825)) (lf 1531963) (lf 117112082825364) (lf 132507192090831))) (node (node (node (lf 630789) (lf 140754468831452) (lf 630789) (lf 630789)) (node (lf 1044936280432230536) (lf 16644104312) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 864796144299327646) (lf 14967070927)) (node (node (lf 29139004497941) (lf 3277089) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 12214517814) (lf 16040583343) (lf 16040583343)) (lf 47834058006599) (lf 13208364209916567371814)) (node (node (lf 120407194820755) (lf 3211609) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100949364644900102929465414) (lf 68726792478765)) (node (node (lf 2886000675) (lf 1105925) (lf 2886000675) (lf 2886000675)) (lf 102816351084699) (lf 5704851481) (lf 62129722499121))) (node (node (node (lf 647185) (lf 17249050865) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 14228267092) (lf 129205167022243) (lf 129205167022243)) (lf 106115691389089) (lf 140752388227232)) (node (node (lf 7822230218758660702340) (lf 3326257) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174817457) (lf 131953878499386) (lf 16174817457) (lf 16174817457)) (lf 1663051) (lf 66527500755045)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (lf 35737953558581) (lf 14027448525) (lf 139104127639757)) (node (node (lf 10773132750418740527108) (lf 1089608) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 68723839311917) (lf 12765570287405265141786) (lf 141303419347153)))) (node (node (node (node (lf 1335443) (lf 1859763) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1187975) (lf 12282290339) (lf 12282290339)) (lf 139100905971869) (lf 68725718605853)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 105563317338136) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 15772442819)) (node (node (lf 2214797333) (lf 3350935) (lf 2214797333) (lf 2214797333)) (node (lf 12550824083) (lf 16643981384) (lf 12550824083) (lf 12550824083)) (lf 1053962173398212802) (lf 1925227)) (node (node (lf 10805829783) (lf 3359091) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 1744981) (lf 62129856897071))) (node (node (node (lf 319495) (lf 136905708339384) (lf 319495) (lf 319495)) (node (lf 15637733513) (lf 1106006) (lf 15637733513) (lf 15637733513)) (lf 4228341791) (lf 16980353229)) (node (node (lf 12013707411) (lf 3178773) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 12080300084) (lf 4228243495) (lf 4228243495)) (lf 97926090784102505085681668) (lf 130307766132933)) (node (node (lf 50031738724379) (lf 3457359) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 16912449622) (lf 103915996881045) (lf 103915996881045)) (lf 15906513101) (lf 1071986469458690218)) (node (node (lf 106113677910169) (lf 3391869) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455803985946) (lf 6376054855) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 139104060407996) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 17248805085)) (node (node (lf 86321931657363) (lf 3309861) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 128655075131446) (lf 62126769446957) (lf 62126769446957)) (lf 56630687948871) (lf 135805726957799)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 131957099724906) (lf 105015777091751) (lf 105015777091751)) (lf 16040730831) (lf 68727060930637)) (node (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 1794139) (lf 13577312605488242360368))) (node (node (node (lf 647199) (lf 141303956250817) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 14630920282) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728441) (lf 7181475939)) (node (node (lf 30238247673875) (lf 3473717) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959857203) (lf 116561118134336) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 14832378013) (lf 3457383) (lf 14832378013) (lf 14832378013)) (lf 66524816023607) (lf 1080978823360118928) (lf 132507057823917)) (node (node (lf 15369281699) (lf 1089622) (lf 15369281699) (lf 15369281699)) (lf 95507501207548606221221916) (lf 121510733439179) (lf 132506789224625)))) (node (node (node (node (lf 1089541) (lf 16712130743) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 12080701492) (lf 15503646887) (lf 15503646887)) (lf 9298023808194401632412) (lf 14832853205)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 59930430972003)) (node (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140480991253) (lf 125358553464916) (lf 29140480991253) (lf 29140480991253)) (lf 5436448837) (lf 61030076801067)) (node (node (lf 12819095707) (lf 3506547) (lf 12819095707) (lf 12819095707)) (lf 12416622745) (lf 6241820693) (lf 61030076833871))) (node (node (node (lf 1368199) (lf 208915598770268) (lf 1368199) (lf 1368199)) (node (lf 15637880997) (lf 15301927012) (lf 15637880997) (lf 15637880997)) (lf 106115691405495) (lf 9298154428528259072156)) (node (node (lf 14161207443) (lf 3211543) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846776247694688404) (lf 131956025983066) (lf 846776247694688404) (lf 846776247694688404)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 10805813401) (lf 3539325) (lf 10805813401) (lf 10805813401)) (lf 105016045559979) (lf 12617996332616565440534) (lf 1080995317913600174))) (node (node (node (lf 1417349) (lf 25636487230) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 12215001142) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238779568176) (lf 17248805025)) (node (node (lf 117108525670547) (lf 3309863) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 105565599039546) (lf 11879702701) (lf 11879702701)) (lf 126457193447558) (lf 9076870068535266394310)) (node (node (lf 1946378261) (lf 3211615) (lf 1946378261) (lf 1946378261)) (node (lf 135802505322647) (lf 138554572243056) (lf 135802505322647) (lf 135802505322647)) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (lf 68723839311931) (lf 51133398278219) (lf 132507192107217))) (node (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545760) (lf 6913024067)) (node (node (lf 47832447049751) (lf 3424567) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 126456722931776) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 66528037642313)) (node (node (lf 8117414157133615939732) (lf 3441003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 5704933443) (lf 139104127590573)) (node (node (lf 12148121765) (lf 15301910628) (lf 12148121765) (lf 12148121765)) (lf 139101174472891) (lf 122610245066907) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 811059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 999920078253801626)) (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 4765294659) (lf 15504023779)) (node (node (lf 711652314142883974) (lf 3277113) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550840499) (lf 14227767368) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 16175145191)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 6107586627) (lf 9298226494919463764140))) (node (node (node (lf 1122437) (lf 141303956300009) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 12885426183) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362592315) (lf 139103053766869)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 13134550210374361710628)) (node (node (lf 6789122479188201341064) (lf 3424585) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 138552693194836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 100344827939109294114947140) (lf 131407546245323)) (node (node (lf 8191210140627843104918) (lf 3424633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 121510330671253) (lf 7449927727))) (node (node (node (lf 368657) (lf 141304224653501) (lf 368657) (lf 368657)) (node (lf 1044936280432230564) (lf 16107044871) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 105015911309487) (lf 6376054863)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (lf 1026937276964839556) (lf 61029808365607)) (node (node (lf 120407060603027) (lf 3424599) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772698647) (lf 131956697071716) (lf 31339772698647) (lf 31339772698647)) (lf 6375989323) (lf 68726792478821)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 5839069209) (lf 62129856946225))) (node (node (node (lf 918828892453732484) (lf 141304224751857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 589841) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421881) (lf 122060556337312)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (lf 5436416069) (lf 9076870067985174806694)) (node (node (lf 6241624093) (lf 3375461) (lf 6241624093) (lf 6241624093)) (lf 9076653869361651826838) (lf 62127843434569) (lf 139104127639781)) (node (node (lf 1351717) (lf 12885426181) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 12765570287955625000986) (lf 141303419363537)))) (node (node (node (node (lf 1204359) (lf 2023635) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 16912449541) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 139101174472877) (lf 51133398294605)) (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 98966247473176) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 15772475619)) (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 15435874376) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 16712016101)) (node (node (lf 6375596055) (lf 3441009) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 14295916691) (lf 7584211051))) (node (node (node (lf 1105927) (lf 140754200477928) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 14227767303) (lf 11879637129) (lf 11879637129)) (lf 4362592287) (lf 14832804045)) (node (node (lf 82814444134824463330082835) (lf 3293455) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 105565196386356) (lf 3154468903) (lf 3154468903)) (lf 46734412161093) (lf 128108474425509)) (node (node (lf 828750302635262088) (lf 3293515) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 99517816152213) (lf 15704342614) (lf 99517816152213) (lf 99517816152213)) (lf 15906480331) (lf 131407411765419)) (node (node (lf 10625473221738958618640) (lf 3187075) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576115755) (lf 990909030104334484) (lf 132507192090799))) (node (node (node (lf 368669) (lf 140754468831420) (lf 368669) (lf 368669)) (node (lf 1044936280432214152) (lf 16912449543) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 864796144299262110) (lf 14967070879)) (node (node (lf 46732801155093) (lf 3178789) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 119858981978166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 13208337187768711561254)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437233557518980268054) (lf 131956831289446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448523) (lf 68727060930661)) (node (node (lf 3422871587) (lf 1089543) (lf 3422871587) (lf 3422871587)) (lf 855787295844221098) (lf 8120868889) (lf 13577312605488510992464))) (node (node (node (lf 253959) (lf 141304224686273) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 704529) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744825) (lf 140752254009504)) (node (node (lf 7822230220957683957892) (lf 3375413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 136351925076026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979623499) (lf 57731273498697)) (node (node (lf 14832345243) (lf 3359079) (lf 14832345243) (lf 14832345243)) (lf 31339772813337) (lf 132505178595533) (lf 139104127639725)) (node (node (lf 10773348923200854310916) (lf 14227767301) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 68723839311901) (lf 122610379350227) (lf 132507057660081)))) (node (node (node (node (lf 1597587) (lf 1728691) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 10200743943) (lf 15503515811) (lf 15503515811)) (lf 7084401006900703232156) (lf 68725718556749)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 10201137176) (lf 11879686309) (lf 11879686309)) (lf 14161584323) (lf 15772442787)) (node (node (lf 3825410069) (lf 3375425) (lf 3825410069) (lf 3825410069)) (node (lf 6863008549520194945170) (lf 16912449608) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1679437) (lf 61030211084363)) (node (node (lf 12819112095) (lf 3391859) (lf 12819112095) (lf 12819112095)) (lf 12953526453) (lf 51132995625029) (lf 7584211023))) (node (node (node (lf 581639) (lf 140754200363192) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 14630469639) (lf 12416589989) (lf 12416589989)) (lf 4228309039) (lf 16980353181)) (node (node (lf 14161191059) (lf 3195157) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3178833) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 125358956118106) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 10805829785) (lf 3416479) (lf 10805829785) (lf 10805829785)) (lf 11584825526706189451290) (lf 6376054807) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 1153060608667254972) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 12080021521) (lf 58827831861283) (lf 58827831861283)) (lf 35738356228145) (lf 14967087265)) (node (node (lf 99516071190675) (lf 3162407) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 131953610063926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 981886983952621714) (lf 3178845) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015777091735) (lf 136355146301546) (lf 105015777091735) (lf 105015777091735)) (lf 13893198023) (lf 68727060930605)) (node (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 52233044189267) (lf 13577312604388730732592))) (node (node (node (lf 647215) (lf 17249018049) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 15301640209) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728417) (lf 6778806339)) (node (node (lf 30238650343447) (lf 3522869) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 12885606464) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 66528037642341)) (node (node (lf 12684861589) (lf 3506535) (lf 12684861589) (lf 12684861589)) (lf 66524279136281) (lf 1728595) (lf 139104396091597)) (node (node (lf 99517413499043) (lf 14630469637) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187765) (lf 121510733439131) (lf 141303419117745)))) (node (node (node (node (lf 73733) (lf 16577781943) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 12214255623) (lf 100617059360931) (lf 100617059360931)) (lf 9298010295745849426076) (lf 14832853197)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 57731139264549)) (node (node (lf 88520954929289) (lf 3547567) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538930286629) (lf 126458065109076) (lf 33538930286629) (lf 33538930286629)) (lf 6241787981) (lf 13355938164705535475786)) (node (node (lf 14966579355) (lf 3539315) (lf 14966579355) (lf 14966579355)) (lf 16711622837) (lf 12544200348022960848916) (lf 61030076833839))) (node (node (node (lf 1630343) (lf 208915598770236) (lf 1630343) (lf 1630343)) (node (lf 15637717129) (lf 15435874311) (lf 15637717129) (lf 15637717129)) (lf 106115691405487) (lf 1826911)) (node (node (lf 12013756563) (lf 3227927) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 131953475846196) (lf 12819243183) (lf 12819243183)) (lf 954875284410613892) (lf 1062975421309026468)) (node (node (lf 87421711769747) (lf 3424597) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 136354072559706) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 62129722712165)) (node (node (lf 12953329821) (lf 3359103) (lf 12953329821) (lf 12953329821)) (lf 105016045559963) (lf 5839167561) (lf 1080995317645164718))) (node (node (node (lf 1679493) (lf 25636356158) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 12482723857) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779568160) (lf 17248788689)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 12482838586) (lf 106114751783085) (lf 106114751783085)) (lf 126457663250566) (lf 9076870068535266394278)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (node (lf 7010591510958326464662) (lf 138555109113976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040714439) (lf 132507057873125)) (node (node (lf 15235080355) (lf 12214255621) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 51133398278171) (lf 132507192107185))) (node (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 15704342545) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595480224) (lf 6913024035)) (node (node (lf 84023517438318590189256710) (lf 3473719) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 128655746220096) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 5704933395) (lf 9298240007368016167116)) (node (node (lf 15369347237) (lf 15435874309) (lf 15369347237) (lf 15369347237)) (lf 103916399665325) (lf 122610245001371) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 1204357) (lf 679987) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 16107217008) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 990912328639266970)) (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 15772459235)) (node (node (lf 819738705199775878) (lf 3359035) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170915) (lf 704584) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 16712016103)) (node (node (lf 4228112411) (lf 3309935) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 6107586579) (lf 9298240007367613317292))) (node (node (node (lf 1220741) (lf 141303956299961) (lf 1220741) (lf 1220741)) (node (lf 11879637157) (lf 12886007872) (lf 11879637157) (lf 11879637157)) (lf 35738356211743) (lf 121510733455517)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 13134568224772871192612)) (node (node (lf 828750302635278484) (lf 3457353) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464594523139899412) (lf 14630469718) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 131407546245291)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 16711622809) (lf 120960574963908) (lf 110620845065368920025317422))) (node (node (node (lf 630801) (lf 141304224522429) (lf 630801) (lf 630801)) (node (lf 1044931881714614408) (lf 16107233392) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 105015911309471) (lf 6376054815)) (node (node (lf 29139004465171) (lf 3293467) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 12214403126) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 56631493189671)) (node (node (lf 120409073885339) (lf 3473751) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (lf 6375989319) (lf 59930565189677)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 8120885273) (lf 62129856913457))) (node (node (node (lf 253969) (lf 17249050873) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 1187912) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421857) (lf 140752388325536)) (node (node (lf 6641530511650192507012) (lf 3211569) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 126456320278586) (lf 16174686381) (lf 16174686381)) (lf 7047094345) (lf 1908841)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (lf 9076653868811560468630) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 12885991488) (lf 55528894275619) (lf 55528894275619)) (lf 35738221977629) (lf 12765570287955624935450) (lf 141303419347177)))) (node (node (node (node (lf 1335431) (lf 2023603) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 16912523388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139101174472861) (lf 68725718605909)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 100065759117336) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 15504007363)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 15704342600) (lf 12282388627) (lf 12282388627)) (lf 1053955576194228418) (lf 16712081641)) (node (node (lf 6375858207) (lf 3457393) (lf 6375858207) (lf 6375858207)) (lf 12416639129) (lf 14698569923) (lf 62129856929839))) (node (node (node (lf 73735) (lf 1153058410315186360) (lf 73735) (lf 73735)) (node (lf 15637815463) (lf 14228185172) (lf 15637815463) (lf 15637815463)) (lf 4228341815) (lf 16980353237)) (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 12080185396) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 130307497681093)) (node (node (lf 1269787) (lf 3342667) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 16107044950) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 129207851638955)) (node (node (lf 106113677910173) (lf 3219847) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455804051498) (lf 120960574849172) (lf 132507192058063))) (node (node (node (lf 630829) (lf 140754468700348) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 16912539772) (lf 1400875) (lf 1400875)) (lf 864796144030826654) (lf 122610177917086)) (node (node (lf 46732801187861) (lf 3195173) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 13208364209916567142438)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835849238) (lf 136354877866086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 62129722662989)) (node (node (lf 6644097059) (lf 1187845) (lf 6644097059) (lf 6644097059)) (lf 855787295844221082) (lf 8120770585) (lf 13577312605488510992432))) (node (node (node (lf 647175) (lf 17249050817) (lf 647175) (lf 647175)) (node (lf 1053937981860438178) (lf 1187926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 1859683)) (node (node (lf 7822230220957885309060) (lf 3391797) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 50033081278531) (lf 66528037642343)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (lf 66524279136309) (lf 16174948559) (lf 139104396091621)) (node (node (lf 11611185315) (lf 14228168788) (lf 11611185315) (lf 11611185315)) (lf 68723570810925) (lf 122610379350219) (lf 141303419314385)))) (node (node (node (node (lf 1597603) (lf 135255098540210) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 10201653272) (lf 12282355879) (lf 12282355879)) (lf 9298023808194401697964) (lf 68725718556701)) (node (node (lf 1319057) (lf 3211529) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 8634112179769926238370)) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 14227783764) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 61030211084331)) (node (node (lf 14966595743) (lf 3424627) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 51132995624981) (lf 7584210991))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 14630838362) (lf 11879620745) (lf 11879620745)) (lf 4228309023) (lf 139103053717709)) (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 1062977070778040516)) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571348) (lf 126458467762266) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480325) (lf 1062978719843958954)) (node (node (lf 12953329823) (lf 3441021) (lf 12953329823) (lf 12953329823)) (lf 11584834533905444192282) (lf 52232641470535) (lf 1080995317913796814))) (node (node (node (lf 1679505) (lf 7449862207) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738222010417) (lf 17248805073)) (node (node (lf 117108257235091) (lf 3211559) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126800) (lf 136351656640566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (node (lf 135802505339063) (lf 138554169589866) (lf 135802505339063) (lf 135802505339063)) (lf 14966972619) (lf 68726792429645)) (node (node (lf 15235063971) (lf 10201636888) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 52233044189259) (lf 132507192107241))) (node (node (node (lf 9961593105864873607174) (lf 17248952513) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 6778806307)) (node (node (lf 47832447000599) (lf 3359031) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 119859653066816) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 62129454227529)) (node (node (lf 14832345237) (lf 3359083) (lf 14832345237) (lf 14832345237)) (lf 35737953542169) (lf 5839167571) (lf 139104396091565)) (node (node (lf 125905692565667) (lf 14630821978) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187757) (lf 121510733373595) (lf 9445818464107210014928)))) (node (node (node (node (lf 172037) (lf 136356019617974) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 12214919222) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 16980353243)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 126454038577176) (lf 15906349229) (lf 15906349229)) (lf 14161633475) (lf 59930162520101)) (node (node (lf 101715631349911) (lf 3195205) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538930286613) (lf 128657088397396) (lf 33538930286613) (lf 33538930286613)) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 121510330785989) (lf 7449960527))) (node (node (node (lf 9739988966106397196292) (lf 208915598639164) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637881009) (lf 15436144742) (lf 15637881009) (lf 15637881009)) (lf 106115691405471) (lf 6376087639)) (node (node (lf 14161240211) (lf 3162395) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (lf 1026932878448541828) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3490133) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (lf 6376005711) (lf 68727060930667)) (node (node (lf 12953329817) (lf 3383707) (lf 12953329817) (lf 12953329817)) (lf 103916399648939) (lf 8120885333) (lf 1076488969238724782))) (node (node (node (lf 1417373) (lf 210014103650366) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 12483436602) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779502624) (lf 14832771233)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460911) (lf 116560715481146) (lf 12953460911) (lf 12953460911)) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (lf 9076653869361651925158) (lf 16040845519) (lf 139104396091627)) (node (node (lf 12013887651) (lf 12214902838) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 52232909905995) (lf 141303419363561))) (node (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 15704662122) (lf 7315234859) (lf 7315234859)) (lf 9445602264933327044768) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3522871) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 131954281152576) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 2214846491) (lf 3195245) (lf 2214846491) (lf 2214846491)) (lf 11511308769138242404376) (lf 6107619411) (lf 9298240007368016167084)) (node (node (lf 15369412773) (lf 15436128358) (lf 15369412773) (lf 15369412773)) (lf 103916399665309) (lf 120410684874907) (lf 9445818464106941382832))))))
set_option maxRecDepth 524288 in
private def p2458667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2caa659ccb30ef21dec65b4cbb8d0a1aea65cccb30eee1dd465bcb9f00ca32d6207884e9967212c426840d173f18ac5cf4977908226c444a897713261c742ef88089963102c19b4ca999520c925e4c7b1179132563c4885891eb23d464a8822995f0b941264cad84220922493c991124d329e210885c98430a6c03248f38852216a447c39f1061222e504888b11e630843738ca7103620644ee89f113fa0d14386888f13f1329e1b4883098d708141b14c2186d220d2479c88b141223cc610881b13ba0dac6534c219842329c373870d0e0e1c3c4fc89fd140a2ffc4b4888d136e2e2c4338a0c984f273c41d4c2186d220ca4e7cc05136123ce445836918d627544ec88f3139e2f864f6896b97c227c2479c9d9111628244f88369106603c447989dd188a309c5f548f38dce0d14386870713f227f4447c9e90ce2133c5ff8cab0d99222e504888b1842276463589d50042007c1d38cad103620644ee89fd05e20c94479888f12d620d43738bff0e1a27e2656cc6b13aa31261d388309117282461089d901e232b443a886710e227945068a0511161084214842513ba278440d8c48995b31ac1d389d499530bc44ee4c8d885221724a2c9a7128930864f88c6b13aa30846464941937e2502610cc21194f21d44f24c2193e231ac4ea8c21191b0e7c6538830984327c40788c21191a2772610c9f10b6a10a442e89bd112a25946568ca918422812656cc6b13aa0e7c4198ca7939e27b45f0c5bd13d1273e40789cf0036038c5f0833705360ce2610c6e70e1a1c1c65389f913fa0d1c338879118422ffa655cbe312c932a637387030e12328e65189fc994f1b9c386870713f227f45ff8791194b25ac42d888f1389328e5ff89f89943202c64fc1ff193b1c2c35c4c9b899e1b2264cc687102d325e0ff870b0d0e1d7435c45418a7e150260fc395183d325644989aa99270b7c23b4c91860a0fd419a495f872a0bac23b48af92be222603b8889115d323e1ef83b0991b206c6228beb070e20cc613c421040a309a645c8130e6532261c3883298d731ac4f84c87829e0f52642c77100c9320e205884e99031e8c42c4c7f90ba31f6602896498f71cec41e4bff804600845ff4c798ee2200262ec77518b931de5bf88f098eb1e44639c6710d9131c633886cc98df19c43c886e90d9531b610d86dc98d717144f44c69858e022a633c703105931961c3883098c723bc48b45418a822162630c399106123be4da88ee98a7314c42c4c5f936a259a62ec77700c9316e5bd879117e131665fa885a98af1e643684c55911a2692629cc0716f5314647288bf935a22fa627c85d0a92216a460c9af118131363ca885898970bac23f4c4986160d82445c021003e0fa419488ed11de222c4784c278dce086c38689fd13f227a461384cf0ce227144b986cc91172254445888d137a245c4db885b08b61f1441e4c4789760192622c81b06060e1c1b04c4387b620fa620c80911da26fc4c94c3f896a169a61ec77b00c930ee3838c39874620ba61bc8ed112a26f442c4c358c7a2162619c637109530c641f8c2f934630b64da89b2985721d44164c29980a23b2613c87110b61e445024c25873220ba611cb9111d930864b386cb111625ba60fc2eb0901305e2c48c16983b1e2442d4c1b87b20eba60cc50b0c11305e30d8602982b224c47a4c13881a019249fc30307060d8a448c891127d30464348830981f219c418493b936a24ea606c39d1065302e5d488f2981319e43cc86c8980f2684602c9bf1379300e4d289a71319300626686c897ff19c435248d9933e23625fec38d105d241e44a890697f7008400f832497f30e344184bf78dfe20b25fac9a713852fce33c880897db2fb44d04bf193422fbe44a89bd10b52ec65d888ee97db22544de885c97d70c0c40d838706c52fa63818be790e220b25f2c2f307be0c825f1c9bf12d92f86407880d0b5216ac19b81790a6a01925efc6710d452f76203806497b715e44044bb98a562ee25ecc2f1137a270c44a888d11da245447d832308ba043c1a54bd7854a095a5eac6bb0d7214dc3b9806497a71aec35c853709792ef62ae8bbc97a309ac39c4bcf8ce61cf438f4bcd842a2f2e38386e097931ebc0454bc79032205a5e2c6730e8a1c725e1c6730e8a2e2438e8bc193622efe4df8976977b0b2c0454bbb8a5a0a4c0324bb98a5a212a5dbc8150782180a5dac68b102d2ece4b38bb1936a268a4b9c99112e52ebe104820b170b2e140024bad879e068c3014bab829e180a5d4c88f12d52e9e07b834a974b222c477832297471a3440b4ba18e1a1ada5cfc62900c92e762028b8e97371ccc39c829f0a5a01925ccc2c703c5229e453889b80a22206440889a972f1e2c3654b9590f600125c9c00500a221ec4d68898972326fc47b4b8f8eda1dac0324b8d885e216a5c5c74d17130fa441e4b878a0a128a5c2c07710fe26bc4534b83914e01da5c0c83b16ff22344db4b7d892e124c3984b7b8dde208a5bcc21b0dc12dde37a882296eb03742d54b7383e20ce25b8c0e30b552dbe55c86ef15792d965b28b6296db0de45624b6b963a1bbc5904b6583fe2d925b4c0e501c601945298a5b06e2298a5b3cac70b862b2a5b2c369066a2d8e5b08ac506f22aa25b0c36f06e62ab25afcb5f168e2d3c3748b5896bf2d7c5a086ef16892d7e37586f51699) (q (ReplayFast.packedGroup 6 0xf32648c1ff192138563c8874d0f9e20f416783d708f1384e1b78ab09c23133c5824e0f9c0a2c8a706cc911561382e387882e9c131c344174e078e9a20f26b2cd6512d9381658b8e038b862c12700c57f163137fe3e78dfd907a3536616898a990b0f541e6816b17351dfe3b98c848efb1df4031877e817f02fc6a64dfb86f20dbc579843b159124864d689209bf319c43c886ca9bef086c1af4df585f210bc1d84df3971a216c6f8c425158937be11083668897018402f878088931624312884f19ae180414f816b177201921b2c44b010a11221aec365101e0d72636c81d18d937b621b8deb8c8e217268bc691103a345a6f4c8051b46216a6f3c6cf1bcb31644b84de3888e2ef26f0cbb10641377e31c863700c93776319863500c9376e239846906bd376603080630829375e19c833502ea03a26eac44302020d826e9cae907b62bf25e9cbd300561aea6e8c2f908460d226e7c70f1a3937364ca88089b9707cc35c4c69807631a26e4c027005616aa6e3c7090d7d371614b84149b870bcc1788ac297b712c45ed86a1175226626e0c6030c0a127c2874dbf8ce219cc5a54dbd82d6181a452c9ad114936ee249850e99571b2465586a09b73009c0ba8c5c9b6f009c01585ac9b6b0bcc1904db18e8a20ea31dca6714de36c431d493d934e24f26d9c3cb102d36c630d85bd14d51ab63e686ad131536be4d389689b47368c4e24dad885236a26d5c72f0c1136a61788cdf06d636926d3c74d18ea35ac41d4925934e249269bcd370c3618ea6d2c9b71a7e0d2a47fc91d11fd368e4b986c89b431cbc1ea4d9f8f221e3453d868d14fd36760ff82429b3710bc1a54d99817a05426cbc6851b0b0c0c40b4d358ce21d346714d2b8616205a356c9b51a5518ee697809b012e014c02b86ad14d618ec6c28d35150d301e60388589b2b363442e4d93862a205a633c81918cd3646338879117eb202442c8bf5132d34e63748c751a7a2172356c62f0d5a29cc697809b012e182c3358ba3150e34e45374d8b8c7e16ea69cc57f151629dc02a805710e22a0c3c3874d0c7e20ec4d889bf129a26f42f188591a4613ac3c4879114fe34e453d4d6d842a1b72694cc2f10453116210835e912b1bfc36e46ad94e634bc04d809700a6015c6c5866b0c76182c44a86ac974735b4537489587ae29bc31f857f15160154029883f136226fc4a689bd0bca217442c812f0842299c2e18a8710e221d4541841b083e22541858d5f103631146948ba28d5b29bc697809b012e19ac3568a6310ea364a695c9b310751ab65378a730c7e15fc697809b012e014c02b8d8b0cd618ec545860b1a5627044da89b3129e17940978d911886297c1858cdf14ae1ab46c9cd6d150d1ab640d838710660cdc19a85a10d5a205a6c8c453112934ae229807b00f20154029807d00ae217442c8c8d084210943c48a5b14be0c2c1e683cf02a634ac009801504de14343438731102e1d7440d88789b17362c5334d8f90b6363660388229b17362c543862f0b9229aa6c5cd2f0136025c6c24d89938a1f4c6c3c991131d3616433866a9b071bc464d4d8190ce20b26bfc309102d35f628687369af71a140ff87010d7535e6212885a9aef19cc35148a9915201da6bac6fd0d6d35ce39f883a9ae3245c22e4d13802a053c6894bc197821c7a6afc097012a0e7c6af4d6f87be20fa6b6c5c314cd34be697807d00f2186c3274b8196ee1d345c04d6b97c626c26b4c7cd1acf26f46b2c9bf1311358e3de8730912b296c03d807914c6113c64689bd112a26c441f83d707d20f6c52b8a5f1ac30c141e74d5f81c604b26aec9cf107d356e41d8d59939e21626abcb8110452e8e691879114fe2e8c53d4d558f16354e33c86c89aa30bc41904d4f825e17926a6cd33102d352e39583d4911b25c444689c310b1352637f87bc9a8f1cec3504d45819a0c926a1c429191a0d246a0c9c31a7f269c47d4d3d938634ee4d389709a731a343984d3794d634d62e48a669a67004c00a86969a630f5c41f4d2f94d634b653785bd14cd319640d8c649a5701e402980bf02a534a603c8a1301760412693c099012a34961c88cd09a471e3442c4d218b22054268fc39106c534761ce882e9a372ecc3514d1984421b9268bc2210dc1345630f884e9a27143c3044d119392246e22e88939126246a687cb7f19fd3436214834896ff2dfc4b44d0b895e1a82684c58110f9341e3a288409a0b03dc681c42306953406435885499ff1d1441e4cfd88520d2a67dc42919f30d2467bcc5911f533d64e1885a99e719cc39e86f50d4121fe4d7887e914f229c03b4cf181ee0d32677c2f1069533b63cc86ca99d70f6422e4ce986f20bcc1ec8320913322640284ce78f1a2a0a5c0cb811349339637c8ce389621a82670c85b172b10841e6487d90fa2e5266fc3e9107d3376066832299b71a845c0896899b301dc3d388ad12ba261a605cc0b0d45217e212885e925326b44944419892614a426144178832017c20b4cd78b12180a619c86d19aa304c3ba8c3299ab213c426863918b9334e41f89b1112a26f45c64c798ae231e2668c21b0495304e2078c12999f14cc29786b6999b1ec410f86dc99970e241af4cc7998e332631987791095331e61e8cc59096213431a8c1299872ee42864cc18a72019431a8784997f14d425e4cbd8a6a130a65bcb290dd2) (ReplayFast.packedGroup 6 0x22d246ec9ad11b923564d688d4915b269c456494d936a37324a4c9b5129d24264da8908915726fc455491d937e2532486c91d121924ce4b08952926325844a4454b9322152a404c99d101122c64cd8808915b265c40448ab93262022451c99910111a0e4b186828a9724cc2a5452592621492056c8b1015901de4568076913f22ac03b40519146014244ec89d00a1221e44f8050800b221c0024885910a0012441c883000937be37786f316212f4634a8bd09b4f1ba46d34bd986da2f62655c67119552ebe0198bae817f02f405f4d358de234d2689c5911a2532e64368cb896d3009c5b4487b804221ea62bc67918ad378e01e8de298731c3461c4dd5861a37ba4d2c81d134936ee40e8df69b2f0e2c6ea4ccd903a365a5e6c691199903f601880fc85af024416b42d981220b620d6c08f0359034600f80d085ab024416a41eb804207aa0f6c02103d9083e019820e841b00cc10644d5806a1352259c023096515a60498568807f1a445e6401d803a00fa6c7c28f1c550a3604c828c99230e546484cbf805632fa693c7071a4d32f60158cbc89b300f426c44db807a136a26ec03d09b9130601584c08ae7026c2b940e7804e039a075c02701d503a601380e881db009c07641c1812e0702020c03700812f5e13c8bd6977b00f45de410580720412084c0390211041e01c8106821700e408544bd805612f2077c02701dd0bb604c82ec844b00ec11244c38056130a25fc02b097d131601584c4840700a41014c59804e38b261dc5291b751066015841890f719c433d867d000a07b443d89ad11992fce40282fb03d61a8a146c28d05d926961858df6932b018c20f446d88da383a4b8c5090c0111b61d1846d12db21cc4b4c70f106911b643a846d10322c744b68b210f222c5c1d1842110b6270c4d38971160a20d437884cf0e1a31d458d49678e1a20d2236c46d1c1d23de0df866c88db23dc2368c3a91f726d44ca8bf291ef25a458e846d12da10ec5648a2f14d610f421f808b0a7a10842b78e0d164637ec6c783a1072a2a5c55882f111ee316447d834b01ee2c5a47bc2f105d62c7453489ed145a1e2473387ff0ffa208c582870b0e76268c4d289a1163626d44d389bf0ce2259c4e188f70d4221741a4834b094e06340798bae9b1f37ec5178a6b12da10f421f808b0ade0bac2108e2f1c7e363c53589ef0dce1bac4c7877f163537ee4b6843b159237ec1ba8ab1152e0fd40df8c1e9c7f29ac4f787890f321ff472c8b1e9c5f0fe40de84809c1b0e8c7054cf5837212024d9c55f0aa21ffa4c7c7f90aa620024b4cb1d12da2c843c8846d0842263c591896906d22fc45bd496996d62c744b68b210f2210844d98b1b0ce238bc67a89a712d226943518b7b03ca37ec70649b392da10ec5648421136638fa4c7cb0508da0e8c7048b1b1c5e19c4374896d0f22108442d89c3138a269c4c8896912e2263c3508c7509bf137c3e6446d88da383a4dec5090d1a1ecc398446d937a25b42368e4d8e0e20ca4dec96d08762b242108875164626f458d89b310ee38fe58e8b2116d61e446c749bd90ee2c74338887516461bac4b6846d08762b242108b210f222c144378b250e9a216c4de89c31c7e1f32722c70d10652f261b68ba692db25b43738b051cea2c745e482eb16421bec7318b2297932c1473a8b1d179220647238b2297932c1473b8b231c8a39945828e75163a25b473b8b230df62c845358a2f179239340db847e9c9b2c144b68e771c9a2c8a73bc96d07461b9c4194e7592da1b9c53589ef0de21bcc3768b2116462c6c17583a310e6382423c880b07f20fdc032877f199e20024bec99112f939ce31e86649ce310d442d4e6592da1b9c53589ef1cca2c147388b1d1cd22c8c37d86f916422c6c17587f90efe0fe471c4e7192da1b9c53589ef0de21bcc3768b2116462c6c17587f907461dfc1fc84789ccb25b47328b23160a393637d8e4c93670da41b789b29cdf0c84478c9a711e139b631f8b189cd707f435c4979936a25e2732c96d10e62c8458286f11cca2c72734c8191875399e3c486e7163a2dac3cc86eb0ff22c7c3ae8b1a9ccb25b43738e638746398640c88329cbf06741e74e5d8afe2c5a72dc5710cd139663b0876300c9395e5c7884c9cab098c1e64e5382c620fa452c8a500ed394627e87309c9f0a4c1374d53899e354a726c8771641392e1f8883e856b0adc15a83489c8b0e847224e4981960fc4191496d92da383a6fcc163064526f64c68989134e26fc4b889a5137a208c42d836f06822ac46fc8c9116352286028895d1141391e2e18b169c8b173c54b4e43902a0f3a720c73f107938f61d188349c2b1fe429987fe93673244558496d874621d441a89ef14d60e8c43a8e3d164a2c5c582870d0e0e1c3c58d8b1d1642133c63a896f12da26d44df89b31312385271fc9a712d225c435084df18e938f61fd884d109e11e423d82990a7205cc0324dfd9bfa1f3271dcd23139e35ca71cc1bd08f938de3388b1a90ff21fc002488185aa014444088e69917322c1e64e3585520a9c1a44e3387ae0f32718c0c30645247e4d7891e9c5f1cec3a68b2507f62132716c0b102d203b2715c1d5040538a60ed81d90799389e6b387ce9c4b03dc54b4e23939e20f2710c9b5136620f270fc28f0799387632d84769c37082433e86ca9c331e6442c4e1784d6))) (q (ReplayFast.packedGroup 6 0x3e2604b809b0cd53e1e317884e9f0b1e3442d4f838ac619b2067c2f307ba033a7c0c73d0d413dfe57885c315e93df659985c316293dee28185729ef32ccc58a85c316b93dde3e983d7059e11da7bac3e3107d3dce1f08f718eaa20f27b7c5a71edb124c7b5c529097d3bce4058ef29e4f162431285a89197232c0d641d183a23c9a7b4c8f106453d9e25e86bc9ecb31dc6b74f6398ee0c8a6d1c7a3099a368c6404f61928a16ea7afc81910362b427aec0c30c1616a27adc42510b93d2e7a586009eb31d7435b4f578cde1b2a7aac591061e205a7a9c8dd04b13d465aa8673168d3d3e1868f4d8d2a205a5dac30d17693d2e0ce86069197227c465422384461b927a4c1690162039a7a3c1690b593d0e1798f429e8b1d944294f4387ba37e27a0c52311353cfe12787329e7b0f8441e827f075d3cee21984311705366e17c8d9a87670ebc1d9830102753ce652b800d0022003c4c94f379d3a2a6a79ac9a31342242460283b10bb22172799c9cf10b906160c280a702753cc6478890a9e5f186444389569e5b003c4cd4b7f96fe20f2795c70917f93ca63cc8b4e9e4f1c6412c4f25964616242d44f238972169a790c71b04b1033e06783269e3f25cc4514f1d90321b9278dc67315753c6655d878d15793c5e427884d0ef62e7a78ac6770cea21fa789c57b0afa21fa788c6870d713c3e0ec826c9e1b19cc45589650d453c2e1d88f09825e180a428c8510c060f5c09783b09e0f315448548bd86960ad445e80fc9e0b19bc4554f0389621aa2780c79115f53bfe5a2878d16853bf657e878d15fd3bee3398b2c996b18ac65a4bf990362fe277cc57b0cfe22b277bcc6306453bd634a8ef384c21cca778c0cf06453bbe0cb847c9ddb0044006803a9dd7028409d4ee98d0a1bf435c4ee791ea36d2772c1750b513b8e4788ee18646030c2d44dbd96b61e445a84cc59d2218a43158cc488931894427884b053e16246db84491b7a1d943bc806502d605d430385ad1dbf155c61d4dbd8c4a213c425829f0b1236dc2248dbd02ea01945dc8607016237ea6dec29f0b1218946db85ad0a6e12fc03284931b793b763d486da9db7216c76cc90d13913b5e3c88b8c9dab15ec2be887c9da72be437f8afa9da33b244a68ecf8b0e220a766c43310b93b2e53c8a3d114d3b2633f8ec78b0a2532762c7991d87301c4114cc38eca330c6ef884a99871dec343884d05360a4435e87330e6e12e42ac8cc29d8324a444c4ebf9126272275ec4cf155d3aee1d288349d73206c4164bfd90362ff275bc36b06452fd633c879917e93ad64e088589d67157426c4eb18d0a1bfc40c86da9d5f03842d74ead8b1612e42514eab8d0a1ada754c4330862229a753c81306c13a96068888511713a8e381882e9d430be47464e9f903620c41c6839315253a7640d839310613a6e09b8b929d33029c2f54e979d2218e431b8cc5971e3312539ca730022003400789609d2b0bcc4a64e93874a20c2742ce8502713a46425884f081e2e3a45ec8bd11513a3e63a8e8d929a2702745cbb9094614dc29a884a9d1319c44a64e87929a19c45954e8591822e0a741c2f906913a0612e87349cff09ac6424e7d81ca102419b4e7b95a61d145674e79833a054a73bc77f00ca39d625d86bc9ccf0b1416481e29ccb087c3724e6384d639643994e3f9cb21cc2717c0890aae38b639c89cd04d933b633c8cec9b9b37c46e64e2b884a10bc5624df190ba31d46f84e0f98ea2b546918ad29c1b1e2c38e4dfb833a05426fbcdbf1bab1d143504dcd95b632345614d8f933225fc663c6730d4128ce5198b530e8a2d1263ac42f10b92fce5738ad105f210bc1d74a4f8052009c19c4a4b8d2a0c1c40b4a478b161a4c40b4a438342041251fc1a1021528ee34786da946f0c1c40b81d7066928ce39f874d168528be07085a902f616340aa4a2b953603dc5664a278d261a5400c4a238b5605dc2d34a1f8612163440b4a1b892612d44f14a179ade20ec3a68ab6942731dc41e4a11862a00e401d835c941f01840a849f7807a00ec37249e38e6227343c349d38b12142c28185ef097e169a4e8c50b0945273639882930e71272e1788bf2937f21bc66349b58dd231d200cca07003126be4f989ae935b27bc4d649a793ce269a4cfc9df133d2676507899c9337282c4cd4999940626624cbc9eb132d264e4ed89929323275c4c8498593fe26124bfc9fb12fd258e4f1896292c327dc4b0495d903a375201fc819007d254e4e9895c922727444a94037804a00da016c9cd0059006e00d8912851b00a46c7408b85720a32020c02500810076046802f00390046008808a801f003c045400d801a022a00cca47003126be5198018935b28bc00c49a7944e00624cfca1f0031267652780189337292c00c4999948600624cbca2b0031264e50d80189323285c00c4985947e00624bfca3b0031258e511801892c328dc00c495d942600624a9ca1100310206040801880ff01fc00c403d807a006201dc03b003100de01b8018805b00b400c491393960062041c083003100e601c801880a3244c02848eb922623aa03bc95d00ed00164ae8004925b257449648c792ba231a44fc985113d221e4c28886910b26144424883933e220a468c99f11a122f64cf88bc916f267c45b494f935e25fa495c9af1255237e4d788de919f26bc46748b5935e) (q (ReplayFast.packedGroup 6 0xbc41b5842701f60d2a6e4c3e71de125864b089ef0016002400385bf133533ae1b5842319d5277e0058009000e410a4b0c00b0012001c2c98f91133a3fc430d89610afe277c6e4469d8d3a208a4efccfd13ae420c7f8860b20d2279c4ef82f106d641841d38a0aa107009c0128007025204b40c9810aa0c320441f4802b0052337c4db88f118aa22b419088230dce1a74830508190ba313c4574cfd93e633f42e08f9099fb41a44f380070012002c4ce89df13e603dc67e860b1b5933f683489e707d2277c4f980f705e20dac01580270b5e27bc066832311da2e4467e507f8e1a20b283ec867109d41a67fb8a0b001600240039069132227cc2e289eaa0f7202c41650798f3e22925cac24f172941de21b834b031a217283ac521107541ce05081389fef27ac0058009000e3fdc2e789909ee30fbc7b85071886e03d41a54ff787423fda837c6bf0f061a1c35d506d8b1216b2835c9910b96265a834c3a51fed419e30a883aa0cb0e5419c4ff7804e00947fb50638672119419d490f890e13d21f9c887121e0fca830c6bb13f5417e45589a0a0bb1f3427186c8a0b70da4121505983ce3c4a82bc2d1056a1f3a82ac21920a70b7c166505190de213a827c21708820d72826c435056a216a825c2690e653b4676884f4a0871be44cb4db78016002400388152086002c00480071b6e41264cd90478b92265a68dcd1b104541160cf8124a08737244d650419daa23340f5503f8cea19dc43e49ff8016002400388710032121438389fea0571e446ff4db78016002400389f3205627bc6db903e9427284c1914db7874e36da630c87518c136de0038009001636dc4ce880f106220cc43880190e1a1c1c4fd8485130940f6003800900160db41bb899f17f2269a81cc4cf1aa936de81e88151b6e40e44f9503f8b82264281ec00b0012001c4cb862f13de40ee2de89f2a07327bc2de89eaa06f203c418503589b21b92819c485003140c645589b0a05f1ecc716502d8aae181a815c8151b9135de0f48d76a0531da43b38064a04f038c19b502580c2017c3c250238822104c0324c21909a212c35c81791841408620184051bbe019429b884a88931124312884f1096100c202853700c9405e14d9016a03f051c303501d936e20f280dc1bb0cd940664a688f8a02f05ac20f501586962e965d288f8a027203c1e783d50522107a808c3cf05220f52601c7cd1806208a807c1910cc9403615681cb04ad402e6b083d30586393a804c1ff0d71369621482f11b4a2e227d9cdaf11e21a8c7cfc80506413b762c48fad0c363d2430189d30c0d369e317884b109e0a7c6d380650a66198c3368471032f065c0e04da782e205d47d94d659f3e1a825ffc67705ea22b2491c68d1db9247e1f784df8eb220f2259c67705ea2532242c74d0ce21ba43c88bff090a1b246558da712de34ec011852118be30b44c68bdf107a3e6c3e68165050e01442a0893909ca15a2242c79117fe216437486710e9a137c2a38d65131a262c6d78c2d0d4220ec24284b3124616cc26a44b38a42247c2cc84b2a00b0e1c1af5001806a40026b2c79117fe21642a384df006a216c6b2818f0dd219c43a68f9b0f9a229449a90050d422ea44dc883b200f14742b450058a8e146c2b44bff8f221ba4338874d138627044e28daf1a7630b46c38bdf0d422ffc637883b107a3e6c3e78287038a148415381651136228447388d305aa2e240f544df8f221ba4338874d200a21644e189c51b5e361c26f86a0a00b133c53687910dd21d3480284e30f99401601a87910dd219c43a6898d131626246d78c2d180a2f7c3508bff107620f442d8287095e05946b29001913640026b2c7910dd21d3415982a918de35943e750038d1e1a444cc50018a8e3ffe0c78b829ffb086c1c882489ff7031417b832281970fa41bb88f11b5e0ca419080cb018a201417a86a30d4a1d5c3ac84a717253cae4398f2a988f16a42d58179188d2f7673e8bdc972f19e45cb4e2d902638b27fcc00f002200e27fbc1bf02593fd63208c809fe71ea436e4ff1804e00ac2d74fef8b9e17145984fed8b8e2c1a7f5c4bb1ae93fa632088589fcf15c43364fe58b9216fc5834fe3966a18fc5944fe18af217927efc5710cc53f7659f863f16653f6e55385cf16293f6617487fc9faf21ac4274bb197620c8a7eac1c704f609620e4c1c903d92fbe5f789b09fa705747974fd190ea198a7e7c8751f693f3643a8e929f8f242c4e18fc697f321d45fc4fcb926a16f42b44fc98e9a1f327e3c3af0e2e216a7e2cb210b7e2cba7e1c5cf16213f062d4860b1add3efe30886131d513ef64d8891d0bc53eee48689ba9f7304dc09980d09f6f2cbc2e18b109f6b06fc3334cdd86ee33727d9c8670c5e16bc33686670aa214bc2b94fb1853e10527d7c491097d3eb62c4861b0b5122be45786489f5712642aa84d89f5318d44274fa78cce19b42a885729f4b171457a4f8b90b2348c3c88b4a97ef20645fb4f07875e3c1c4114e919d2218d47c54fa399e63e8663e8d229f3f2ea44514f9d9616172458d4f9b812602443e94f99961e172458f4f9788623e563cb885a987b1de461e4f938b862c227c4c16f0cd93a5e2c98f911d2d380e2df8e029a5f34bc7c44f91804e00ac4f7862f0b5d34be04b809b1a5e19b27c7cb2f1f1b2c442e18b589f173a4472b840d1bb9) (ReplayFast.packedGroup 6 0x5e41488064926724cc4e34ce38e7a338a858c68b0d7942be2c8858f133d42b629c817900c93b3e2c28ecea1570c1481350a982ce054a853d0a50c6a377462e840310993a162f585e3030e057474250a5909e212c2028c5ca1472e3c209884ea143086436e4d0b8eae342a84fca5b001e0034008899ea13b216c627805d05562e0a84ac3090d1a203c18389f7060a38b4296849309321b6c6bd908f8e0a1e1a844c02300421aa2835c05113061d6a82dc69f1f3d41265bb8bb319e540b62c4902d19ad290e05d8a42a07b294c0078011001a264281dc2f106d60d22814c815101a0d7c1b1819f020911263c58aba800f001c2245021800e40825eec00717b9408e00390229ff3001c7fc4c3d800e30f27ffc0072051395e0038e569843001c6104c47800e311a6d3c0071b4d3c5e0038f16998b001c6624eed800e3bb273bc0071ced330e0038cc29cc7001c7314e7f800e39fa040c007010138fe0038e3e80ff001c03f4039800e00e2508c0071421020e00380828077001c01d403d800e00f24fbc00713ed377e0038dde8eff001c3bf4ddd800e3772642c007190939660038e589baf001c6eb4cd5800e3352660c007198131760038c5c9867001c6194cb3800e32ca4dfc007137d304e0038c129973001c65c4b9f800e2e7a5ddc00717752f560038bd480cb001c0324b9b800e2e6a5c7c007171d2e760038b9c9fe305e40b683d086573fc4317832b102a169c7fbc537097d3fc6003862f0656205404189530ede30f43bc85730b523fc40b786649fe3001c041832b0eca1de42878953187a18bc40a807f0b5205a4303864e9da312fc2d644738c7e2162195c62f1096219c429884b08e6269c6f080190656266a4efc5290a190cae003880f102a204c01d803d0b520cac768899311de0de44d18b7b13be208a768c3d705de030c195899306f20c8a239c007081611a423983fb14213a460b581509bc318bc6cec86b10950eb643783ac940f0a3c13649eb800e27aa4efc6e70dc226121d6c395000e0eb4503840b12a6320c42689df053214e4032878102ee07fc19e43ad8816213c003840b075a12044a98d9d1cae281c4268c3d0a721e0414e833d037e18bc07443ad88160e641d6899a9b3b102c67084810732266c64183ad875a2132670c40b02e6213a503c40b10da281c505c7771099281e436840b109e001c4a98ddc93b705b40a9484986de0bc46f088228a370e546ce44878a7e3ffa1d6c9df0a720eb4182830312c6267c2178635000e266401d803712a630f462e806512fe006414e82990dea1e3442d89c318aa416c41143ad800e212429c89df13321cec4a9802d1226006c31a8c3d18ba01944bf8019053a19cc37a878d066a0da44118c031346268462f8979180a363c3518bcf0e3a348c42d89db0a82146c0e382af090e063c4b1888911520eb44978ed094071a3440e86e493bf277c4ffc99b13df423c4d749eb8f121e444fb898493cf0e7419b49df800e1db44a98b8f0826219c6ee884e8053001c01449db800e02047278ce093af072c10749698c8e10b443049618d1a1ea436f402990de3a42012c38908762692005c38906b900261c88968800f25840058009000e00944ed8029070e0e14844899a8053279c012c00b0012001c014836913be282c4f789d7004a27aa4f7c9df207a282a4f5c9eb13dd277e0058009000e0de47fb89a68053002c004800713be00a482449eba076265a014c9eb005127ee2de89ae8053258440d802913f6002c0048007106620c443389ff133927ae4ef896100160024003839320d5277e4b0800b0012001c4d689df14160e444b0881b140620c24efc0070012002c4d69095133a3fc4305802913f627ac4ef883a93d7001c0058009135a42544ce802913f625843a68a0713d642644cd909b8b8626ba84cc81b212f1c3c5f349df936e31544ef8822a12b18bc7f84f659eca2f92837c68d0f6a412a7fec19902093e4631f8d228fb71f6c3344f2b8e0a31b26dbc64310b932ee3228c8093cf279c4ed4c6b8f32216a607c4a70cea1a925cac0f118d5293e2b787f69407258440d8009000e002c2c9802913f63e444ce89ff106527ce21688a6804f18fc42e402592c2009c0128e9d025a19847f849e79b6e293a0c1c7071ff90606300855f0e6101760c0818310b9016e15e82ec80b30e2c082402993e6282c014800b000e00244b089eb00b20e4c4c885cb1f2101664f98a0b0052258440d8c0e80570e4c082402993e6282c014870d00b900a60038009001626744f98a0b20de264c4b08db700b6016401580291e56371c38489e7083e1cec3ae86bb19762e24501866f130a26e44d8879912fa30146bc871f10b62e544b1506f92c236dc0138029070e0ce202ec05b00560174014906ea12730b448b5091871606fc23b49f38016002400389f3211f170c4cb508d856642320e6c1cd038a0c82846c2a708b52e4e04f8b92a11703dc1a7496192c2276c6db80270052422c505839d0671422e6db8027005225844ed833900160024003839b211326442e389aea10f183c41f4c6790e2319a1f2c3e506420a0422d5085a08622a2841c26907a941a646881eca0c3151c3644961800e002c0048961135d410e46c820e9e670b2c2274cfd8c1e18fc7998cde92c333f44eb8961074e420a6a1c63f1a853bc61f4845a884f)))) (q (q (ReplayFast.packedGroup 6 0x19a28adc19f018145664e08b8ca2af10bc17c8350a2ab15cc33151539076273c6465151890a2af232cc0530cb206f472c87fca29f085c665514d9556452e6bc89cf2219452610a8248a25b12c48965147885e45164a689c110c535666ac8db0a287027443e51418f322aea0c5c64710ba062c2dd513f899e44f63cc8caaa277014c2858503028e053c0328b99010144e62758738a26f2aac89ad10d2267273c7ad4dd58ce63752898c4b1225f133c896c6ed195544ae55582f91551340e1b58d02a22340c441d510b95d61d345725109816e0542882c6ed0dd22c4269acabd15622ae469a8aaea1ef014c0068ff888932af42248ab8a1df3c7c6aa50eb842e0d7a872c175083d2e965d28ba6a1ab014c0078011001a2672867c73b0e6228ca865c19f177937de1648d2d80a634b227cc69309f135de1b891048f731c4c6fb47478e8e35da371c05302d2019236fc6e30dbd1ede3db80890f7113e627c90d49b4b0dac6d24a1b892e286a765c9fd1d95424e33990ce9fd71dc47f54e2f8abe38ba827c6f12071338e3398ce2890f024c2434e658d223992802c6952195400e1c4904e83a309fc0e84ead8d123ab2787c2c11e1d1abe35790ea940f07545034ffd8d1a400a776c053001e003400889849d6f014c007800d0022269a730c0b71ff9357e029800d0022003c4fb4d2f84362d3a634c05318d134b60078eec9a4f0fec4274ce7885e3a0a653c3e917930dac6a84ba38622205a5b4c3df14252a2e066836d06452a1e5ec8c8c950718f46534a7f81c629ee1cd833894ef0f7c41e4a73885240ea537c6ff1cc129ae0ed822494cf10044294a6384d61cca52fc58d0215296e109835e8553117423182a905ad294e178834c92a719dc0e286a289bf229403ec7a510b60acc03e43e187c2137a413c2f117911d4600a80e68c77357442d409b850a0a2c231409785060b5a04ac42d10b901f633886ca80f70c0c80240798ea2226202bc75f1095014e5338053221101560b0845c80a729bc04a80531a5e21c45418d27072229ec722895280a7014c52f8a63084a025c31d809b1a5a29ac332863d22162a2c42e89c31a7e23c403e80790c9e3eb406183db00f6296c17c80551d6e3ce202aca5b08a6015402b8d5f16d2441452940959a5e2e8c543882721ca43ba029ca631a5e34b4535910b151601ec03c807d17462a1c4388a8300a60da404a8a531abe439479c883306d629cc52d4095812a0dc452d405397462a1c6738a632126014a539cd270e1a44424a9d0f714ed014e04b863b0136199431e885922162a2c03e807b00f234b45358a531abe3ce41f4805300aa114c20f8d2f10e22a0c04b863b0136199453989c3138223c46168b8b171229dc39d873f14fe193c2c48fad0b4e030c06b84b90646254c177826b216d44a61f4910f85e20c8a673cd2f221e29fc5d18a8710e2339a887cd2f221e21c4884510f94c6114c54187891a5e18ec6968a6b221629cc04d809700f201f43c8887914f62064332864f0b123eb42d388170166286c8874a639a5e298c43a8a870b8629ba893c6130c22226a50dc4b9143544963de8732a2470fb4890c617107d439640d90e4a23f0e4c419511d8dfe20ba88dc4211839295e2c7881681330dc406683e905e22e948824095813202541b4837714ae349c53d848514ee07fc386824c9ce31e5c73851198eaa20f414187cea22f0e246dd4bab8b222eaa88ac42b22271e9442d511194ee43dc53d510f8622254a886c3db107914fe29f85490f99442e697886722132e8c54351078f1a35e2882c429174d440e285860096f31c045bc5101867202bc6eb50f9850a116a69bc36704620d82539ca73150e34dc87c50ff829e0f4a87ec7450d4543ee308883a9ca723bc61683f11ca60ca287cca6714e62a1c40880570b92173c5358a530b4e16a406b849721da1a2c4a94cdb8e9a336a878c60f107529ce31d881100ae29cc53585a7092e12fc408863b14e629ac2d384970b521a2c4a98a6701ae43be52990938b8a29ba6cfd09308b929ce69790f114e629dc8778a670cde1bdc25886a112ca301431d809b012e199431e8d9ea1ef219c2428a8aa1eb125c2614ce38dee338a6cfcd9f10b143be5398a771a5e1d348774a739a5e29cc878c871150529ce345868912a6015c03e86870a1e29fc697863b1022026c04b807b00f243c4545873f0cca21d431e8a631a462704616883b107a183c1ed8a7314be43ce0a78606a1e3219c69750ef90ce2a2a876c497097d43ae24b8ff6a1d3253447c8ba6a1cf15fc7468026817302ec05c8816a1cb025c04a807921b9438e21a879710c143866028c4ca1bf162c79150dd825a04ac057810a8dc7202c37150db903a205a86cc0e30b51435e3528805064943563b384b70e62157425150d385d61fe2847c701211d43462078b8ea19f1cf438e4f6b96fa3daa866c177197e005407450cb84d61cda860c339066a05d486050c9860a0cd4863c3fd07fe0192862c3070d16430e19c83350d721aec0ba853721830a7c03250bf969a42f637d8b0c97331a54392829d1732321285cd0b90c02180c284814d213e42ee13483cd05961cca85cd0b704d242e42fe8509079e068c84f50b98e62181c2af814d213d42de1e985fd0e6d3e561548f94a16b1c1c60650b3907620fc3a983e31131271e40783cf07aa) (q (ReplayFast.packedGroup 6 0x31ac8ba51c98b1a162c4d78815101a20441e683cf1c520994135816d027e059c596800f2396157c8e451cb8ade19928e4c63d0ab621643728799165545d68ba8b2aa38f2054072833aa3870fe41fb8064a377204435e84bb0b3e39d64298e07880a212620180648e472cbc26f8b29237a268460289a91b0e268c4bc8c2d0b1a162c4d78589164e1c8c5968d230f1a216c424824f03aa097c73a8b331c0e461637d8b069ceb35cc39f85d70e41381e8ca8589164e348c32086430f1a29b451889f117ae055c2028853109e1cec43787cf0e422bd47ca82d309da229a5ebc81100ca30f473a4849884216242c6858b135e20544068811079a0f541eb816b02a606647208b33187a26fc8dd8af5097610a435e8acb03a60d9a391c589165e137c59491bd134230142c6858b135e2054406881104d61c8c210885b0f121e445e8873316561d9c8c282150dc91c8e4d7826b079a0f5464283d702d6054c7ff8087010a066480287bd13be257435e86b7159607940fc86e710922aca26fd1bd134230144d48d87134625e461683ab0b1a162c4d781c30b122c9c5368a31102a1a648e184df165e1bd439183d717ae2cb48e2878910b610841ea816b02a6021c04281990f7a2574565842915ea0fec7038b3297af19cc39e8d230f1a1c7c32186410f9e0a945c188df17ad47164088bd10e662e7414f852d0f0d1c8e59785890b1a162c4d78815101a20441e983cd033610840a9885b00c2017c3c4878d0f222cb45958bd10e6646143c386e51cca00a4110844e89bf162459391c3237a268460289a912e6268c4bc8c2d14da28c44f8858d102a20448538b3309be0f5c4ed83d3079a066c21081532152216c627885d02ae1e2431e8643238a2cb433987451b621e8430885d7114a1c8c13e8898a38b20443f5873289bf29b451889f119fe20f441f8b2d0e761d643ab86130e6622643c487a910b62164595818f0c821bac26f51c3a37a268c4bc91c310221e242c6858b135e0764406826b165a1e64595878d165e1c1436e51c38b1a162c4d7826b165a19cc1278bcf0e3e2cbc3a28b33214f21ac85351bd8b16203440891bd0dce46fc59591c11d652f063398cff0e8a2f028e0d1bf165616342c58215135d3ace36e8eb30dc146fe3798b06a37b208c87cd1bd15960dbc87c8ab2a37b0da42c6858b135e205440691bd15660de457a821308760d7a8dec3690b1a162c4d78815101a084c1b191b1a052038c8d850f986d20dcc1ba8af515320fd48554cd990b6313c66c428b851643e28ddc15300ca066c20191b984be0f32868c3c92315014e02990d09733014c5cc50ad80a642b24e3c053138d430602990c0a193014c86450a780a6429a852c0532149431602990c48053014c014400780a6001a810c05320412f760298bdca047014c8114ff980a63fe261ec05318793ffe0298ffe9caf014c72b4e9780a63a5a610c0531841311e0298c469b4f014c6d34f1780a63c5a73bc0531ced330e0298cc29cc7014c7314e7f80a639fa71fc0531c7d003e029800e801b014c006401180a600426efc0531bbd1dfe029877e9bc7014c6f14ddd80a63772642c053190939660298e589b73014c6dc4cd580a63352660c053198131760298c5c9867014c6194cb380a632ca4dfc053137d304e0298c129973014c65c4b9f80a62e7a5ddc05317752f560298bd48083014c0204bbd80a62ef2032c05300c92e6e0298b9a971f014c5c74b9d80a62e724edc3d3079a066c4ed51b780a634b40068011001e00f436f51b58ce21bac35051b380a6189c3118064a36320542c5858d067207c401c51af81c605c40b99027102a16a28d6c37916f5417e179837920be2dea098c89d026222a287ec67321f946ae14d8202a353014c0208242a34f0ddc7fd51a580a6408c426829d06753cb602980111e59468e0298ddf0f054686408919f8a6e14e42d650c380a607fc861519d88522bfa7a9c3731ea5466e333866b0a6215ca7a9cf531045431e02990c6a3330a7c14e833ca10b2e343c88f9718ea152421782f91d0641dc842519780a62e3c39947db8fb21f6a865c053103a0d8c37090cb0db9397e0d18e5ea32b014c316863100c9464e31186069a371bd468d51918e6e1cc4162826ca31f014c007800d0022258a8c6c7310e6a1a548c5c2c304d9428e02990a3109533160298869198946261d18e4d15722acc8c48aae9c9b2064726518992da2af426787910de246243648053074625b455e896f18be21d441a88310e1a203455b8485158200a455d8ce3156218bc2d3884b109e14dc6095189874619c455b91878e1a21d441a496d874625b28c2c555093214328c1c0170a0e09ba8c0c0530a06019431081410c0545fe40c87070db945f61898311132545ee042808909b200540825109833244223f5c6670fd619928bcc16f038145de39f8abaa2eb1bf436e51738ce633fc3a28db10f421a8c6858165050e221c44d89571706190c30c4a83980a2a0a8b8c14707a545be2e78aaea2db2afc8b5cab30b862aba8b4c3751551459e6028026a2cb21dc86948d591aa23328b1c3eb05a6116a4e5c899113a229446889cb20ad45860df866aa2bf237444c4f539356224c4d08b911346242461683db05f2310c8868f731d060ec41d7852302ba1cfc44c908d03963d4a839c5e90bc60624839515d8346) (ReplayFast.packedGroup 6 0x2c9c26f8ae10b3e2ccc51789a3185a268460289ab11262f5c57a82b503a608145c88c41165e205442e8d511d0618f45598acb10ee0e0419a833917ba16847ef4bd787b61094621910d08ba116c30886130516226c84e42b5945e26845c88c051346310459784df15c229b45188815101a15d44088bd70f12365c56582f9085e41dc1a482b5129a1b145958cd90dba19cc37e8b289b2f28bc4d08c0518822cbc2cf8b330b122c9c26f8ae10b1a162c4d78815101a332c210844108862174007863d0ade21dc6a88ab3070245848144d51934630b41ef82f31e6a35ba5ebc85b171a10846658aca945f3104597858b101a204439188230dce46fc8e08b2b0dba1b843d784d88e4728bc565872315ea3544220858d0b1626bc221800f08420da46208b2f102a2f5c4d88c0510ba18f443b856f0cc619ac2d081bf08ce2a6419b837b22dd2f5e5178acb0e462bd46a884410b1a162c4d78443001e3104597859f1666137c5708bd715660dec6b78a990c1621dc2b788f697af28bc565872315ea3544220858d0b1626bc221800f06d23104597859f166620544068bd72052409c1eb8ddb08ce2f7441f856d0c1619b26a8ca2f15960da42c6858b135e20544068a5a9883167c59984df15c216245938a6d146227c48c28c7710461c8c6208af498ef268c4d08c2d180a3e5c63b8d510f2a3fa26a8c4331ee63efc45290b298ef26846028f97134630b47b9885d189e190c4528b83224e42ca620c59f1666162459384df15c216342c589af14da28c44f88815101a20441b48a2f15962f5c1af90290842110c220800f0a7a310455983df05e606fc6cb83af049e078c0f281f31aa22ca4096874d018620f463b83269b2f242448689c113763e5c42e8f73107e190c3088613114d35460f9823d1652432c2428b2a9883203440a83630b1a46c25ebca2f159616342c58213135d28be1b4858d0b1626bc40a836f06ea2acc54c80e316e523d62118f528e4716342c589af06f22acc0f88bd68d3b099c007459f902a23d43918af50b3e102c19d85a120a1167e3918af511ea1a74597859f1652162426f8ae10b1a162c4d78815101a15d44088ab305e631041bd836f15322b2c6cb82131996078c1278d51165a3a5c1308ddb08de377c4298a2f171d3546339878d114625f45e74c4189be2b843918af50d3a167c594857515660bcc59786f51046268c4a6867300522cb2391c8f50b3e2ca434e8b2f0dea137c570858d0b1626bc40a881118822acc179837907b21c8c73c4ca7849e078a620c4df15c223d42cf8b290d3a2cbc37a858d0b1626bc0e18a6d14622f5c41189a1180a2e446bc878d0f2218bc5968b2b188242145654c418b1a162c4d78815044231041c183389883163407180e520522e3c198885297af205465348f58b3e2ca434e8b2f0dea137c57081e517ae2acc6208af506f223d46744c418c5e2f5c2cf869d165e137c5708c4120a22acc0f28b290dea0f5c7734c4189be2b845eb8ab305e616342c589af03a607942cf8b290d3a2cbc37a8815101a15d41b78acb19964144234884b1d2e1cec7868b2c981721bc6414bd78b1a162c0f889ae8d3b37843ba8c5d0c721a7455990231fad1a762cf8b291bc21d7c59686730e7630cc57a84df15c216342c589af0aea0bcc60591c10d3a31045eb4c0b95c20de459686730aea354434e81e5181633a234ecae107b20bcc40a85751022078c12784250d3a242c1d74d5185e6208c4d182151d0d07d640a81f508220cea653c36906fa0ce40718a988d3b315447882f306f233a434e88ac97af07940f88ce91565167e2c6858b135e07cc26f8ae10aea104c5598bd70b3e1dbc3bc877b165e1d948d18b2d194e213c5958f0710de2bd2653cbd70b3e1dec26f858d0b1626bc40a880d1022329c10a81e2994f076465382708b3f2044429859f0d79329e0448e6720692f5e26f8ae108262acc179858d0b1626bc40a857510220f5c5eb8179081e2bd41bc8d51165e46146538765165a3c1c59582151cf13c1e33c905e994f204426f8ae108262acc5eb81791aa22cbc8c2840f15ea0de41eb82f30b1a162c4d788150d72329c73cc1e3049e39de2128f069aa31dbc6ce4bd788262acc26f8ae10b1a162c4d78815102230f45eb86b9052210340f18af5194f1b9c391c379040a1094411821313422b2c5c8903a88271c8c208841317ad1c8e40a833b238e168461e885289bf16245938a6d146227c440891bd1346268461688ef180a137c5948723194e0f5c6a884210776216c627885d214e1e243218b33107a20fc39d85230c261ccc596874b0f42229a6a8d1bd134623bc4d08c0509be2ca43918ca707ae30b42c6858b135e20544088d51080a05ac59983d5107a075439d8c9c9aa346f44d188ef1342301426f8b290e46329c1eb8589185a43e42c6858b135e20544068e7707aa429c0a98e79166606640c8883f0c1645d40f281d303f20d9c5598d51159545d64088bd50fdf19943f786669cef204473b4ca78b1a162c4d78589102a20344088ca722ea0f3473bc1d504be39da8bac42110b61e248ba83d30336054a653c58d0b1626bc40a880d1022017c8e4842110b621743c4863d214e4654599917507a6066c0b391cd03ca07e455991cb001e111421e8acb194e2bd28e6c8151022078c16391cb001d45d613581d9165a))) (q (ReplayFast.packedGroup 6 0x167c867d2390dce1c3c8678b4916ae2d6c42e873d244d433e519885d138627046d78c2d0d4220f4855caf907d22ada5f6d26d243247ec1de88530b1209c461d86010c7a49c40078445087a108425286e7219e31f45f69263073642aa931c6e7094a31f431e885d13862d9c62a8b611045433e9368271243249c4007869124d247ec1de88530b1230ec300863d088a10f41658421094a1c140f286e703e2487442e9217219e270c4e08daf185a1aa45c48af897db2fb4931526d84e24864938800f05860b2c936868b0e6649ba939c5c3166549c60d1819b19ad49b6912926ca4df162400985a906b247ea936c0852432005c00984bf00c205448fd526b89b23992932ca3324ca2d22912c69524b9486613880172432489434586b524d2003c0a681a30c0a30ec28184bca4d30c44163926784ca078a932cb570e7a2d6a931c375104548661389218a4c31734548525d85960b0c399525b90ee1ff290cc017098212f434586b500c214a490c922d8346066c30252198026003c63481510586181c40a81e286b305a40a84271a43248b492d86b50c9616244b88589010e0224228868b24ba0c34009902d102e054440d805f04e20d6292fc1190b51497618690daa4b7021c90c922d002e004c25f806102a240b292cc2f3191d48c655c8ab31576413c557522d802e48c491652578cf21b2a92acb210aee2cba929cadd15c249462e28a90a49f2b842bb8adea45b021c90c8017002612f403081510c96181290cd22d0e164862925d24b249b48e46d78d3b0d4a4922925c9c310b949265a18b2916822c2c2678c08a433192c90c4dd596aa2d1c6ea8b5ca45f0e5c8135219a45e4862923cb5718d62d4263ecb55168e2d3c5ae8c6b18fa1ee2794cf2916a949165a1879916814866325922d244a005c25e852f24321f7c3314359902e078c1ac881e8b3f0e742cf5243873a0cd289eca33169a2d4c5a28b2f247644f2917c589002e48bc30052418d222f1a91fcb15166648f62e28aa6a4772d342678b10a47336fc5a18679168148ce5ab872316a148b61888087245a1a2c35a9233205a12ec1e483bd028e078c0328213240a0b9415052338c9648ca91bcb33164a17045535233a46648b291ad0050f6e1582919c6b50d160c4400b84bd243214a480286050f6e0f2436a81e2a46313ec25e522d802e48b4917c4fb097d48b691285892457192c300522990ba489e63e86a0a44b005c26052238426078a910c81f102d487e19a833b073603a290ecb5b16ba2d5c7d18b48a4372c6c58f8b211f462c8a679cb3116522cbc6798b2ca4331ad43458311002e12f4294852f0c0a15841e484db0dae078a90bcabf15522af455d8ab716c241227fec52f097927ae4f587910f1a3ff44c2521586d20dbc1b1909ea137020c84d8f2ca4271f3c3e6883d1076159c0b282831e5d484628e8f2e9c9f093c2e989130036020c0408e4f04de266413b806305221e3428788530c02435431e873f10b2270461689790e4220f441d81650a323cba907c14702ea0f4a906cbaf069140ce819897ea41714e4398520980ca140c71f5171a18e45c2903c19f03320f52902c2c7089d480e0cc80b7021548065a8860f166d47fe03080630839440e2c791029f5307fc1ca833c937f21bc7d489be8f3b1e743654fe790ee3f9a8fec52f0a6a19b2877c67921dd282e1758705049510462088a0aa3f716248168c3b0c0d47e631285891e2e212c3b28c3d02d605d48168607187616b27a0c0651dce3d02180c301115547de4098338a3eb1a1438086daa3e707cc5e951f183f60cf28f7c6850e021b7274dc1331d3547b601d8366a3d70f7c53b8fbb076147a6186807ea3cf0f7c72051e582020d728f1c50b0e6147860668a12a3bf17342e48a94a3bb0fa422e51db9bee1b825bcc68516f1476621d83cea3af15cc33651d5857a1ff28e9c4eb0bc547462af81a30596003a8e7c44318d20c0c1c0844121ee0d8a8e6c7b50f6643da8e5c7af0f6243da8e4c8d11139471e2859190a3830c0c1c18dbaa37f0044006800f135d46f618183831e1946c662183b11e13182c78451a38a720192176c24b04920a54176518586060e0c875518180ca12ec2d351758ae619928b0cb0b162a33fc58751278d221a3c01c50f98a9e1362860d1950b5142160fc8338a0f3080486086bc91ab19348c042ad838a0ab413d88d4a0bf0e840df81269f7f0e8c23c847b05ca05cc0324f538f4241e27a0c0df066d3c3610d881d06c53c1e3f887e705413b9e204840700c93a1e29b80649cab39543014e798b12335c72ac601028e140c0324a2f87d2423419083e511ab083c46a81ec8d8b10a4362867b145d376e1f48919136e270c778845d1712337c142909d02c23d026cbc8110e7227347874d518b1e16444c24c41880639521bec39110650dd61ba8a9306e62a3a1bac37d06ea2b120cbc66d032e198a5ebd0291727084c01d4a2f87d20dac178885b138627044e488f11a7e30b444983490696337c5c483e5064607340b1852317251dd6205880f066a2134641829d0a721e02391c799111a33b22d0c8691d2d167e0f8833489bf213c425877520450ad63918a2f1356224c4d08c05134630b42cf8b3309be2b842c6858b135e16245938a6d146227c45eb8af5056a16842178213159516862c6858b135e27c45188a6d0b12) (q (ReplayFast.packedGroup 6 0x1cda4b8ca0f1ed612e41389271017a1aac92e86b5097625c4717800d132e11342288bf917bb003484d49718b1249742108cd70c0225c409781510a12258c02f816b2316214c399899d0f1211342288bdd1e723b6c92c4d498e1235227b5c0bd141e1aac92e82711ed6068c717801117d93dae05e8a0f0d5609c48818bec92e316444b8800c9d03066c03f85910c052fb69678e810979283e5f68271017a283c93892b3231a0054006855f1ed5463613880bd141e49c42c48f6d0c0e0544030805f21da46427b5cf6b231a12fa959c58924eb3db43004bed817a0b2c7b58beca4973da44e150f5968e49d45ae4a0f883248b45f68a0f250e1804717855f21ea4636031918c941f106450780110c0e130c4088e8180c646425f6c2cb1d02463205ec27117da1ad405e924b25664b7425c91fb029e265c386909aa5bb2fb438692dca5bf34f463552dd84e22fb435a80bd24964acc96e92d324c6479a96ecbab25b6163c8f352db97564ab4300524b81120b0c15e927d187643cc3038081077a051c25b924aa5a700342ab90f2a5830c2c2c784b7102e0d5c86450f38b2243ca8f3c99b208f411c4d65063839a28ba05ed2b3253602f2709caed16aa2d745ac91e7157d2f76181838117ba0cd205ecbed0e1a02f26cad2550aee4b024c8ce411641146e17991ea817b26445f680bd0e02207a05ec99117da09c421086e7017a18f428d8701257e21744e18c5510462d9c7f28e128a3709c45f68d9513224acc2288089187649f415e82c70d6a0e5428d92d300823b9c25b80810612035483152d796262cc42e28aa4a5a70cf41ac8606817b4acc228927d0d5602f24c8cd95256609c421086e708822644406881b103a4b6c9678600932336545fc8d9508824acc5f686ab04e21084373899125a64b5c96dd2bf0c96004400692d9a37e16fc4d652d78c964b563dd8d5ea5a71c2c5f649919b2a09c496988150b1e16444cd89ad007600e41b185cd07162642969cbed0d5609c405e52d19fca3812967c529092612f2961cae70f222baa6cad2b317da1ad4355827106ca1134044927d18763654429860702d60d640a88015061e205c1ab92a91e4e376425e52af95da2afc17983b09b2b4acc226827124fa0af41618bed0d6a365425c84bb010216a406e80db082e492e15080649b2b4acc2268089187609c493e836517da1ad421086e71b2a206c40e83570c0e04bc1ac92a9255e4b0c92552cd9fca2bca6cacbed0e1a3652965cb2525932ccc2de8b14a58f2c3c2de8b2ca58b2cbc91d85baa5831cfc5964d95a58218f4959844d058e0b2c0448bed0d5610843738d9525261b94925885d1386315441192c3a2da44067f2837915e5365696092b3089a0af4163836517da1ad41818d95070a4aa41b181190485365635592b3089a0b2c163808925261b941b286b508421b9c88083690c7a365495f5101860644041b152c1a56611340448c3b04e249f430052bf96aa2c4c5988b4f18d6133c95ecd3d18114aee574873f15d54ae658b8b05256f171454b52b595ea2bc457d904f15fd4ace0438c3b24594abe92588231346268462a8909180a216c8679141253e27845108a5d1bb62bba94fc2f307b20ec2925cb2315da2d545988b4f157e0bcc2bb92298cf23a3463550cf95fa31ac57d40bd902e180c30080bd25592fb613884210dce2fb42c49271253e47ec0a783bd10a64ab430090cf087a18f42529228a19f2fb42c4929f04e247ec0a792ad0c0218f41de8853028e0f249388421094a1b9c957844f1e66481415e8081092212d424b80650542492c78e81fb219d4ac63cc8862a497079431e86e724961c140fd921716da31fa957c63d0842129422292298c96004491452ad9876124c04152ab86b23c9a954c30306714a9e4e192a59b5e34ec3509248a52f162494b5141a2822ae2951cb4716aa2d745898b31169e44fe3a2913e9a832d5c56c8ac116662d445538799104e35044315229a1aa25fc4cc86730e8a48a2950c4cf19554a7e5f692712537162494d529d872220c294dd29523f54a661ac8faca52f181494ac3590b514a4e24884d8a52302dc082528f96ae4a263cc8b50a50b2c2c59485c5153949b61cd8336a4c7192c008524d801a0062695c81b1a552fb65f68419245a4a1420c92890c012fb6936841904e2108416582c7087a0af4222927d0c0e18040a783bd078e02044298bec96db2db456b836b16012db65b08b6c9f0334fc62a882319de2b5a5f6c49724c62fb4252863d0dce4a3c7c08f1d0dce433c42e9243138607949264f81a4363e0442e89c31b5e33cc2df8f50a51f18f437387fd251a31fc3828c7d1bab3f945798373159131fe63f885d138631544118dd4a51b209440b528b860632c2936c419245a49b420c86072513163c26052878b1e16440414a0f8022003450784c2a50b192c941c01109814a0643687fca4ff3a444294f8190ba270c6d78cf30b7e2d1c5aa8f8116b10d660588358a4fb163c2c88080a4f720c4235866ca4f32d245ab8f8116b549de519883ca4eb2d3c2428b58a4df16fc599526d8982131400a8a0ea4c714bc26252258a5e1ff290cc06100c6106a5f6c491098109c6138921924e2003c9369263244a2fb2931c68b0d6a49a25f6d26d04e24864938800f23f60ef442985891876180431e8311087a10842528bed2482) (ReplayFast.packedGroup 6 0xc3450851a98712003410b900305be03fc8d4534ba45619349a5860299973b9c203830325e614a49988737232220340ec8ccaa4571424915535fa5d21a74148935ea5d31ccc6fb92e90f79016640a880d265a01649b0441b8986486420b841b199a162425e441b882e0c0c90c84c30d6a1aac25e858925e64cc40ba80dd0a12106c148935122494dae1d7818702750ea602083a904854d8640a880d06ce34b49b0803a850b1f4c14287cca6d338145988b230b822a929b3c3b507620abc12c536587d22b6a8c7cf2d001e463c86a8eb7213e006400d891311e94d8e5fd89d894233614187838914214d8640a880d043a0d9a9afc08104d94d769678bed24e2003a0f5d1c903d54cbe9978ac8a6b70e0c9964e6585f22b5a6afcd5f1cca27da5d8cbb1104502be0578038a65f108c57944c3a65e130a9acc1510d3a157c302533f96364cfc59252718e620b1439b4d4986de0dec54744c39a9249c42618710a6af270463a5355a6a61e4456a8c7515d54d4e5738c7515a1301e6038b61104540ce00690d51dda003c819535184ba02049a7c21103c54d3600690d51dda003c4bf80190e9a46d29a5c0850f7a052a948c0850f7947a618791e8997b1d3453b44c3937a1a342618f6d097e4bac398919300c21ed40ce91de89871a344de8cbd0986106403187371e961a748c84ff99ff2085c1af8367071e4a429a4c1fb06694d1e567848515a94d162428afea6870b7c23c521796da485a9a0c5771ac94cfe590848516394a6694c92b2a67b0a4419d533b95b64ce62148ac2a4e34cbc93853379eda3d2a99ac3df07694cce34a869d0e6549c693893130a52130477ad3310b51052e0a0814b1dea0192998c601263e181a77acef500fd44ae6e1912a9a933524997c58909814cb61b0835f0072087487b532b885e2b22994d1fb1e4e4c7e0ce83589a934c7c6a4929909814c9e54c93258b862a5294cc64b1876193494c86069ff300347fc8d2d06cd2d865b08b6d15514c8e2178ad6a64316e44a6531f9a923db425f84c10a5e4c76302866503224a5a97acae5084a2be2975cf6d097e14d430052e595de109458152c195d2109457e51df801a05426a4c61b197902f605e870d1a910ee61dc87910f1a2d2a3f1cb4d16222cbc6a98b5287732d343cc8b5286b70e6419b43578c961582138c709097d02f69758d490d6a09c42c792e51ed6125c24980bd0a6a1b9c3f1862100ca0d5c380881f102e0f1c1dc860924c60b0c15e82a086af124c24884970b1e3dac25c8621002a1084222830b262e4b0400888170f6e4afc076864b06ae0d6c2b0865f024e38168ef8e048fe71cfc57f47e39a921ad413892eb0b1e4b947b58491092602f429a862100ca4bd42c7860907920ef415087f30fc54b9624b84930b1e1cdc92e8b7d079218240d192e4a6371b4c40b4edb968e2d543398edaa6332b3c1b78ab6a62f0c2c86d531584c61cda3f1cf07054247543f1856100214c4e38584be9ed7068c7b54efb9df62ca260ecc1d0e6535ae5aa8b13169e2d645988b5d1ae635ac827531196662b0456c8827154d4636182918ca61f497413187330e6e14243de4e2f87921822698cad30e7e2b52138c0bd1a921aac698925d25d6005c1388e2f03460042986c5ef0e62157c3de530b95da35bc55f5307866a0cf418480e884e3163c13852f9902e292c184807e84e3005428582709a6335243868d30996721a46594d319a924bac25c9307017a1ad429a930b0c3e00540d1860b08421b9c98692f91a620d9422883951dce0af4329865509014c360d192f58c96194c32891d5002134c6305830325ea34c2985c7011a914c163108064a5774c1495d883aa6132c942bb8b32a60f02f497580150b1e124c13852f7a5ee2c7a97cd2bf25f2491c96593059ade4c0e55e8d7315754c062de8aaea5ff0cec19a838501d14bf65918b310b7a2c4a923cadf15ba16f45704d31a57e491c0748385066a4be469892caa5f716f459952f9936230147cc8fe525ef31ac58e5247a5520cec1b48823134626846168c051a62491a97ac17702f20cea975c0bd0c364baa7c4c0871f114bce1c192a8a5e32b8407b8a90a46348c455e52ef96ae2c545998b51209e2d6a976cee71f514bae65f80bca5d3078c04052e7870a4aa2972c55f00214b8e1ef83db15594b865728c4315f14b767738336a3ab0b2c8ea4d49817a186c6a4528384361b92938c535097d3e26044845084e309c43044f6b810e066c61d86089db72d1c5ae8cdb16b1352605e8bdd8a6a1312507c2e9250111ae335846b106125c65928b330b7e2d72138c16d0336054205ec271017a25c476d86ab0d6a497450784b90b1249c425d8d4925a6020c4cb8bdd0e121bfc2b987bd0e66098c1e28065251a3e242d44d498b1249745d58e7919ae020c13183bd078e1ccc1508c990fc61b4c3de4a0f941e068c4b880bd1db61aac92e92d304e24b3c7b5855f0022265c6a48bdc941f02f44b892cf141d4636863833a9db73b6c4b8918d250602f413886e724e24b4c31e858908423db47b586070f12157c1e480110e6e265c337868d1dda218c4e18d3b193646fa941c971017a0b2c7b68f6aa31b4acc76d518b86e6208a76dc971017a09c420c922d21e6283c76d8f6b0abe4a0a7b5c7310e6a20441e486069db70b2c5be8080941f180430288110792))))) (q (q (q (ReplayFast.packedGroup 6 0x266496d863d1c9e3b0c00c87990dfa261220cccbf08314d6e00782111f1d106620c84c09a1f343c3dc5359801e3e3c73382bb0ff94d56007821d1f1d4d465808c7d08522b5a9a5c14d0c9a1812933cb1d0b7e2caa20cc70d0831487e93e826e88331c0420c4f8fa4ce003a20cc70b0831324658685c3165510668ef8a670d6a1aac05e841921e60c1425e8c9100c214bc90f83d71f1d4afe802808326613e3e43c86630c7a192c99883b910b2270c4e08d3b185a4bbc7c78e41257d4cc639892710f794c8e72089b71a7631545cb8b4f23162bea95fcf9916a9106618285290832431c35a83cd1ac246340a786e304c6097c95651dfa3be01647b684bf0a6a4aae2c48ef4a5370204041807f206544ce407882922660a6c19b5297890a2b9290ccf6d266147a61d18830a3bf016426051a9915a270c6e6518f90ce212a899c80f10520ce284dcaaf0b8a2a32807c589266247ec61d8ee3810e0d6273bc573010e154494b4d63a4e206046b14a119422041202cc70d00b137c619d8335073e03a26ccc8150c0e3d2c6cc4d37a266310a60ecc43139e35e202cc05917db186c65f4bd78f2235e2261d2e326ca2aaa05bc83f1076374c39f8aeb18862bfa02cc4c30e0202dc02c884b0dce2f5c43792be97af02dc26180591096214c05e886b10de2f5c2c491fb2652180461d808725552f5e3db86b50dce4b3c25e852f1bb2136c1ab8bd707722d9c5f689a1180a37cc8c7885a97db462c9664bd786064bcc1c19331101a16449ad8d3702022f5a05bc4c30e02130c02c885307ae1ad435580bd0dce1c2c9ac85890976408c60980b714922bb45898b4f16b22afc5808b310f220bcc21284cf1af2270c4e088f1128a34ec4848c9b255e0ebc401812f0c0618f42dd8f27014e030c193827b10f502de05b825d95ba170c57040b78b12214c609934b20460f5c12e80b715722bec94a82f306f239dc771824f1386307212ecb61103e208c40b89a124423014301863d1be102de2c48181016e208c70283691e4e038406b841b00ca2fb49a840b79826408c0c083d7134626a44d088ef12e630147f6863d0c063a440b591df016e0274032825d06d209dc8cb87891af22bd45128af1155a326c43d8db49fdb3d6c5c9885880b3130c38580589c1f18f4333411b86be046c1b34e05a64e3fbc7f64b6595ba109457849ef801a27ba059c85d01664b0220dcd2d21ee0d72059c7992529016680780b3098602f402c841a93231cfc3e7441ba5362d9437384bd0a5e1c0484d8f991c0a0e840df90dd0cca090431e847708360f5c4e189c11a7630b49778fe51321106e707841b15d12d96373870116ca12ec2c4909b077221e42d491a90c7a3b0c1ba80e316c12d9684d83b910f212f429792190cc618f47618b6116ca0c248f451a98cc64c8c2b9500387723b0a02cd00f0166130c35a80bd0e024a6c26d87b7259e12f4030852f26aa400c88483572352016430350038a5e4b3c801800b06ae34b29aac0610772136c3db86e724324dbc8b692bf220218f4302856122124d52880d1011d854d5637393390c02181c31e91df1d86085c1b4835ca67316449b053238a9a4a5a8bbd1771579403e05980871876403c2c48f4aa57f2bb499192bea01f021c61d84bd0a5e19348078604a6471094580529595ce109457d4a11834228428c7c42915b5426e5769323257d28460cc860492bb4d5442c441b9a462baa059c4c30e1602ca0a5c64d19ae052c0c887df0fc219a2059c4c30e0202ca18ad33910b5077e3268605032219a2059c95d0836130c35a86ab017a1b9c9ac84bb0b12077c9ba8a1119ae207c40b80b30b12207c40b863d0302426c18a9333001e1e2415f937300ca06f49b8847701c20da476192d6a137292c4cb8081213528462c4929483bf4dd40ef43a981c216a20efc5892456207c40b8a110166162418a918f03be076c99982bf05420ea4032937781c243029bac589269506062848180a6e709749aec2dd054147a618391e69e031a74974495d89861ad435580bd1e024d644ae8589097648ac9a591a923d20c34109869d03c547a601c803b00153c0638084c2816f085c1ae80b700720c34733933297db0c340404b939e022bfa4aec87909861aac05e9373137a20744ae85890976205c2b991e9172525764de84bd17da4d74297895d0c9a064c334537390f2130c35580bd26b2162425d922b269615cc5c95371a4e217f40bd806504ba0b6c1504b938b5219b48bc812301ae045c5c9835ca6df0c0c1c183348837130c380841a99970a5c20e441b9996106c26186ab0dce4d6425d8ee70b124d2c40f881726de02ce05985a8a6df488466b863d0b1248ac2c983d70ba60c54999878926de28245428aed16262d745ac8ad710b210bc66989c1138a30b44848d871ee6484c95785231fa54dbe89583d70b52030c5b3916d06de2ec29b6cf431e5d4d6696784bd17da1cc439b927100c2004c9ac80870f794d7e3c48ec2a44305ac6cc4ccb8836130c35586e72432105c66589bd097a16245089220a5f330146e64a11901e0c1c18492f9142148862c488170da61ccc148806501ca4302665c4172432106c26186ab0dce12f42c48ccb101e0c1c18492f901062842665c58924412846040918e8837130c380841b09861ad435580bd199647fc25e858924564d2c8d4935f101e) (q (ReplayFast.packedGroup 6 0x9c68ef89fb13d60efc1388edf0c0e0f041eb8331248218f425286e713fe1c3491c83b910b2270c4e08daf185a49dc93c4bb3965a170455043318e1e0cc21dfc27113d627ec8ef80bd10a60efc96d9389062246e21dfcedf1e961c3c198831127250cc676f90f3094a1b9c2e989990036244c4ce80190f1a1cfc386929b1b1e4dec5d48c5f132e164c4dc898b242509c64f589fb23be2ecc1988bab0c02180c72a9383176e05341e1829b0a5209c428491df077e1a549ba8f00877f14a413885090102325439986ab1b650cc64f5918f13fe2ecc05e91df22fa27ec19883bf21e64ba46d9c68d25350efe7b68331817a477c8be89eb13f60cc435586ff03024ba496783bf0a5217f41ea8c992386098c8098175188d2ece4298bb2992b1ef437f8f6c976727fc05e91df1c2e27ac4fd8bb31eda43cc303929b10321a346d9873697671c344f549ff8e1e27ae762921513f6477c19880bd0dce27fc8be8c9513d62ecc6d090f30c0e020404183c30f7a1cd24f5d2151c52325405e91df1d8a27fc8be89eb1b42214c904d0f3253527ae76289fb0302485464a80bd23be27fc8be83310dce27aa64ac0bd23be3b144ff917d0c7a27ec19886e7192a4c4c29490f30c0e266c4c983c326364d7a8bed0050bfa10626d0c8130bfa368264ac9ff0c7a3b148ef8331017a1b9c70b931300c2018c294852f21e6266c4c9803b00724c6c41189a1180a3254405881306ce0f344cf872b191a269c175925a992b32549044e178622385a714c9ff1d8a48544fd833123be02f437386ab0d6a06043858e2917674ba429492e90bfa10640c0863d077e0f54131826900ca05d48be8bb325a545f64cd8993130a006498d87911d850efe18983bf224b02048924e299c5227ae31e93310bfa0f3c407831322fa266c00c931b13d538a6188826b1c52078a772cee500c94ba630383c30e6d106618884189767068406049ff9d8a48544fd91df066202f42528bab0c02180c72a93830a5214240a6826313fe4c4c97483cd062245f44cd8081130a006498d8bb2a5d3098c0a68bab176e0a6c974869525352ece9a68bb316f527fe76291df13f639541318bab242a02f435586b50e164e341e6831113fd4e3630085090c06053472a826317562edc9744ec5a71a477c8538ec49f1f08441664ec593f6477c9c78edf1e963b1418880bd1f1e4e4e1e682650c96003a7c7d38d262614bc0318f8f0662477c4fd938f1dbe181c0a3863d242a02f425286e707ae107c1759323272321dc92d87891d860da423f81bf1c094e3e7c789fb25d54e3690a8f8f0e214e2e1dc8858a6472d545ae8d0f168d3e3e38591df13f61aac7628311102e1ad490a8331017a3e3c42984032712192c3269355103d3e3e3558311102e1ad499193891dbe3d2c9c5864b1f1d4e2e109881ea71318043018529028e0192991c3110dce097c85783cd040a084c1eb83f727124c8c56b538996c2208c4d489a112e630141dc885b1c3e495c9c3cad308522bf2991cb5516b24c8c5ae4ec5a42a27ec8ef8331017a1b9c96d863d1dbe43cc4cd8993130a2664762931b807200ec1b4836f06ba267a90ad1df017a4c6c4de906f242a0c44135800f270b05341ea538393f6477c72a937f8806214a90ad31b0e02477c837868d137a27ec19886e709823db425f92eb232643cc7a587310e6e18f44cd8993007600e43c486d30796485476153738626205a4f5c9eb1d854c6e382870113f6477c05e937f23f605340a7937326364baa713cd230f1a389a9c0c55b0abe1b9298dc2150d220c44325800f26ea099411c931b05994dce2529372a6ff1c04260537d86224dd63489374a15f097c0f14fd1901e0c449ac49fb8b1213042c489fb26f6164440891df0e124b3c95f89fb231e20444fd85890d6a3d9c297806300c24dec26d92cf0e12477c19880bd0dce42bc3db881510224d2c1ab800f1f1e099471483d5083e17ec7e850af8b2220544068575132600ec4cb80391aa226bc00c899906ce133c85782f121dd4dee37f84c093f716244fd84c0a6f308ac16653598102020c03f92d4a46b467456a4e4f90ee198a70fcafb08522b424fdc7010d6a16442c48e4f1c3e26b44fd89969c3f477c2c492cf269612f4297806300c2136c40a8811066202f470f9235083e21dc331864b26b148d69a5881510220f3c71485fb1f1e198c3ef83569c3f162496791df269612f429784db1c3e192c91a535b92f21c7a89ec3e91c81393e2c484bd0a5e136c96786b50b2220448ef90a726964afc3db835713fe387e40a881126b5106613583d48663477c05e830508320cc429a85a52366431c70f918c8663393c38384191c9e3eb406e80e5017a162486c91df26f2299c2528f6d097e4bac7a5852f0c960cc4387929a8663010453383050dce40140078265079a0f5c1fa83330662065c438928d247e49940ee8243227a0b3c1dc8dfea6f30c1435586b50976205c41490c8a6bf4d7c39a537189764632727c0bd23be10649b885890b52393c06e8f6d25d63d2c32589ff060a1a440f89375842a3e3a9b9c999133625fc96d80190c7a3e8a9b8c5890b52393c06e90d926e23db402092eb1e96192c4ff830503e2003c132821105c20f341988242a6e31c44727c0dd01ca16242c983050dce1ad425d90c9218e01941b483cd1ac2098c12f814d1336) (ReplayFast.packedGroup 6 0x1eb482551b98c3a4c128cdc5090f561cc28c6d2d122031624880517d853646ca8b6c589023a440630d85a69fb31e9436445058a0a00426c9cd6107a60b0c1374d6b9fb201925eeca7d148228046ed8b5692e30a6c20f42758d121a2c01c4271969e30245aa42318b1e00440a68608823b44041188bdd023908c63808059a202047429a80590989054658083e9157d01663868058817b20948cd4059823a187c11880590926163c1388609002a04740b6815103220214043853500ca442488080170d6a1aac30580bd0e164cc413a8d6b12e20ee49238c1d259a0b941508ee71b2603b40058389046604949b447f395da307458044b7902a17d480842318e1a08c2198d0c7060a37c2118c11d0c3e4404138811d0a6a02f41188065028e05e47f883cf102a0c441898609255a142c284826900fe3cb400792d88463440408e853500be1c2c35582710c1602f437392cf097a4c5400a858f0f6e08c4198814d096e4bf44b8916d259a1fcc1bc8d28896f124402f8535238612dc17280110ac2197432f847c8fe720fc41d9303227e0fa43f943318d6a431c18292ff066144fe55d8cdf15f9400e92b86cf099e2c3a5dbd18d060a0a3c5db4fa38ce2326a118c6090462404418992ac9db70ba48e182a097db0a4439b4b61a3860f42138c27116c20472138c70d04e12d8629a861b098909c608e861f04e10b6e18192fe84e344045f6863d023a182c25286e7227e09c490d8edb0b7e2cb45978fa3165109c608e860b220244fc4b885350c42019432a865304e23b145f6863d017a4bf45b087010dce491c1dc8ec31a6e0b6c1b4847f25992d8608e913f17da440413892fd0a6a18840328ec50be218f405e86e72022096c1e884b707fa1c041858b612005364e40f8d92a27f440408e85350e161312880c61b02392fb61388497023a17bc9388ec484e32fb408e42318622097c1ea411d84e200542c78493092e047488082310c014406429884b0c0e3d2c94683c11d213e8691c92a49f330e6419a407b903601ea783c55f0f753b16325864d002138a618288169c3b4ad457e4dfb96422cbc2e08aa29b670c141fa83991b6508c61388493092e060408e82310c7a1294373870d0e0e499491c92a7271536ce1e682b908f127ae5968c7f163d12de35a84b7238627ac0324cf18a5e31fe2de89ff8b822a52297cb070b962a62139cb0b1636172c54e42318e1e047608e82710926163c300411d84e2124c2c78015023a08c43038f4b24fd08fe5648cf1152d08c605e8271023a163c24984970302181c00a8dfb0462018494c84c4844720741114231802e0054249858f0c0e37ec02f827302ce01847a58e910e161c043db864b002215cc11888790cd908c616f847704620b32059c0b310b1047608e80bd04e2125c24981810b1e181c0a3852f13fe214c1e183c1094a18f4424921b14ce00540768f4b0c960044373863d18fe1c4410c884b102e196c36982cd047e09042e6812d264d363e5568d8988522aa263fcb55168e2d6439e8c7e9093214c25a884893ff429c08e452f896e2124429411d84e2124c24b81810b1e181c7a5863d094a1b9c08e852f0e0249944ff921b1fca31fa5dbd0c7079927fe38084b5094a18f490e9265092e12444ff83d7238620f44d88c0510b227ec3c4881d250527fe0a384b500ca1c042529265017a1b9c4ff863d176e31fe5aa8b4716b23e846634bb78c7a192c008821904b60b6c16683cd0f120c2c7618305242d27fe172864b002227ac11d8e1d08f127ee42e89ff1a4648d24f5c25b26b914be08e871104e2124c24b8181023a1edc2c78607028e3d2c05e84b70c96019400882db13d6096c16683c1042e0cc640f8330823b09c424984970302163c7a58607023a1c1429747f195ae10a4580452f8fe21f7c0a3863d017a1294373852f07ae0f0c385932313f6431c25a864b00223e641668c95040a343c91949fb8dce12941eb87f10fbe02f45db89fb23852ede31e8bb70c960044603c217059914be05e8c07060a0f34127852f247212943738c7f16ba2d545a78b470f721d143cc8965177e1c7a63fc305079a14bc25286e718fe12d47cc8c951fca2c9458b8b05227e2c7264acb0b0b862ca263fc06504b6498a603c52f0fe21f7c05e84a50dce192c00889eb00ca27ee25a863d10ee4a8c7cc89fb180e31fc42c910113862b046d787b898ff45043cc8b5107d22bea603cab7248a44024fdc9fb22024914687928893f72adc5608d0f157527ae12d9379054114be35a84b70c960194008825b1e0d047638282710926163c3038f4b092e06043858147023a0c1431e80bd094a1b9c325801105c227ec1e683d7218e4c8c29784b50ffa1e2442c89c1185a45847cc85c91636343c592411d84e2124c2c78f4b0e1618f4325801104e2124c24b81810b1e181c0a38017002a02f425286e705c227ac4fd83cd07ae46ac991811d176e4e4429791c2823b0b843738217059a1e243f08ec306d20d741218a11023a19b25dbd32316c2208c63f8ec31342387c3cc8c0513ff2bf46468ad293f7096c162922500c927ae17084a50dce0f0418583cb13d60a84032852f0ffa1e249518ec327222d824f5c6e7045608ec16684790f12301c9a841818b1e3d2c0c09271002109c64f589fb04e21c34975427193d6463c13843bf9b122162198c6ab102d))) (q (ReplayFast.packedGroup 6 0x169a133cf7d04ce296e922888d2491099e6488a5b0b86099a154c1610551099e59689f114da099a52dc9e914ca2c3c133c79910b2356495e414b861a296a02cc14b01ce2d3c8c68b470ce222bc02c8aed04ce270c6d78e2e84cf216442e8f5b18ea1e242108b0104ce2b5a0a5d18d192a22bc0a589c31b5e186c64886711ad5052e02c80e70296217421088590f12170c5708f5b18ea2bd41338b6680b322bc8c685890c364a8c02c8f6d203e39620a5c8af01ce052c58686710c362ea44e18daf1ad7351c9514ba995ba216442e8c750f1210845b28267158d052e4578ba9161a19c4373814b1ad6208c4d18e7998be38be6a391009ad72abc1bc934d15e20c2c21d8be3a3864e6a5d4c589175246cc5f1876118fb04742d34be3a3664e9c8b880650792485c8f38058915f4b4497e426787120bac0a5887708fe11e40de81b7037e01946b58041053615bc12182171a5907be175839510ee3b9c23c414b8ae24e7a073d18d0dce174c0738b471626052c5aa81ef04ce2c8a3dcd2d909e9099e5a7879916ba2c4c8b9896f1aa62cc20f7cb4f16aa1e645a38b5d0e8a2a1452484b1225a31f43dc92a10a8e063c4b288af17c60acc676414b81ce2d748c68b47169e19c431e91c70b12484c55f81ef15da0bcc0a591b324fe440c300812f0a0614240328141028a3cb44cd87ad05c2099c7c7904708421cec8f5414ba31a18f40a541ef957e2d745428a49141218f43738e790ec60b9c71793bd03de2b5c1fb82f116021fc45b68ddb1f0222b42dc8b30a427471c2c4863d231a484c8d991030c024bac28193a8a42718f48e39213231a052e3b1814aa4272ea473c51c781ce4bf25d4c763276d07be13190ff03de266a073d18d192a3df496880e70b12463491c863d220201647fb8d471eda1cec3f48017175226e441d860b25b64c721fec3fd03f60c1419a5173985a317c2c485930c7a1d1490990890f321e7c53c8a3d22e62c32073c0e70ec61fa43f3863d0fbf46e433140e781ce047431e87df0b1246cc93f86010a061b8c836519b923e2262823c69523364ab400747ef802e1a4c8e347df81ce047431e9399237201943ef859126091f7e31e91b9220604749cc8065208e1f7c34a919b266606c43f752ad8f5a4cca60bc877183d039e8c6863d01ce4b440a5c58900c6186c60b910302960d6476847e1955e172455841ef83de098415047df8fbe1f843314f9d874206fc2404a7b81aa29ea073c63d01ce1f9c3f487631cb23b6e0a391b9255a34a60b8866881cf18f48c680e71a5239e40318589277a186c0a58bab24564eec4bf4d29a31a039c7ce423b8a064012073d18d25a216242c9863d277a1b9c2e9861b182e48ac5d58e55028e053413b93b727762614016801b1326265c489899d01ce269c1bc8d292781039e30d8589276e0b9c131811d273221dc1fb8edb047612040df80e71da14f063388b8906f2337c3ab88231e5e26a402a897310ae063c21586c91936151c45751df88420f528adc31323be456c00653bfa2e2140c39b53bd8d26142c8cd904b046145c6182917100c94eee34a904b001d4ee640885f326294e662b89398a76f0ff4173826303f60a828f3c305218e479a9daccb91601478e5a78b550f322a145048d5910b234f41384e2f8616162471793b123c61eac3d68f2d029a404493f51e39cfe266c34991e29c5f111c2228f2d0a121eac71787349cff1a541888e7ea767401470b850323854ec618991dea75f26dc6ed89f3885627ca9d6c7a309a61b229d5c447088a3cb273cd1b31cf14ea690b8064a74f0c14863939aa74b023c0488460a747408c42953a199023aa442e4f758c2e3dd26b5ce591ad54e6e1e783cd028e4e6a9cfc761023a4e624e8c69313a14e7629186a0a737098c03253998ec2140c9cbc61d0a7501564d58893134630b41f68055107d41d66168c5f0eae41d48da5395806a00cc36653938c3e21ac02b53918a0614ea890c3f12241351e37384a51a8e01624f9d12313e53b0630f886b09bd243e2a2890e9ab321644e08979185a270c6d78d5921fa1ee467f8bc50a420a1c0b285431d82243a9c7c19102ce0702909c979185a36c49098bc4a0f3018c83c493f95ce1e6457440af927e1a24057538d8b1218942d35383810e19346e0537b92fa2712981c6170c2a22628c6d18d16264b4c9818b30a6f318240b68ffea6eb03fc01c535f94da28c4457535d8cf61b225b8c58916e14d4629f8547131a34ec604534d955e0dbc563532395620dbc564531b95be4c4e2df8ae0a42f16240729216a60b051430153038b7a440459152ff87be0bcc1d752e98b12186c86c518da5a6463296cc92b1e754b4e3598058a59b170c55952b587be334a8f3c3d30e5243cc30388150b1e16241e9826b23cd4ab672a8605102a1ca41e952a790ba216491a87911c3d4a961dc885aa54716242d352999386270469d8c2d25de4a2670e8b892461476618591d8a4ff46cc66b5279962a133c599526388062e7a92bc447088a003a919c31107aa0b340a6800ea1ff0c4c87f52258b1e142c25187310aba4cc290ed00504d6078c284873305921ef290dc60b184f309c42d5217a36616b290ac58f0c0618040a384ff00c9484e30584eb0c01477e0a78bab202246e27a0c66308ea19921cbc3971e813cb60068f2c93df003c00889eea097) (q (ReplayFast.packedGroup 6 0x507ca1189dd14b228745549407151d508e21185772842341447c88ef11f6337455d5421951a275450a8a5115424f6e9ed8ddaa83f27b45348a2d15622b249978a9701ee340a3f7c6870fdd507640790c2a83723ec4e054198d0e1d74a0bc6b7282b1ae496781fd03e64642a09d2cf0d6d1fbe0ff90c320122f4c40a87690fdd502e96793e5a4e2281c39b53db8cf222b2297c52f2595340e17c836b1a053aee43a8eba830b34fc17c8df5115a0ebc0c281d10416455a297d40b27ca14bc9ed541190360e1c417540f87b60bcc9fe4d0585f20dc4682540d890a4952a05c52f267d50262e08a9ea80334fc6ed53d79652170454e452fa7ae5004a0483a70a5d5026a0083a718fd50061d1839115be0e9c2e99400a7af21c49eb4baf8ce223e447e8d3f129a25cc4e185810b064eb46388ded175d501e21293fca80b15dc9fc540386d60db45495401963a27b45348b1b15e62a5c9978ac9160a2c5c33883db05f20dc43768ba711f2317c61689091a16310c7e9cf3d1fa60ec27c7cf8f16354ffe4568dda9a07376c69f8d02a7fb0ddc0668f699ed2376a9fdc6ed1a1d4fe617c894d11f235da814ce951381375e18185910b1e40a40e98dd6a7ef02c40b480e89913206c64453f5874e20ca88fc81b223d4fce57885cb15254fc656385bd159514c629c8530a7af0d6441a45318a6220029c9c39910694c065588cb5a6022aca1acc05906b232d4433861f1a2a47ac4258765187a4c760b581711b8218142a686689a533c5c8f59022996b01641ac931d10ce187c68a884b1a520a7c0ef8dd9082a1e0463ec16b02e2181433485090ae5077e68a861f196a304c5dc853303be31f298ec35900b24936433861f1a2a212c811852d0a66077c9c94e77873a10444348c83231a1dd4447441190ca10445cf84de86b30d6492693d706b2186c8808f6d023a14dc73b931ca7a7338c586435986b22cac1ac93d2a7cb4f44595435980b21c341ac53378cf23c7e78f8c9a8ac3136c2b04e799cf225ba1acd3e50b12186c880933706b14f6e9f1848527b54fbe1638224a7db1e445ad53eb824e19844185291810e4a4269acd35156d4fa629c8786a49b4b4c8805079801e4932414c80b101a203c414882520f246e4994c601244b198c2a685270ae535fe34386bd244a08040fc91910a124ca493e8d7f01014ca63de9328a7cb4b2c9f293daa7cf2ca42de8b0aa7cb4f5c24293e3965e2c849f0c5bd16214f7e0f280c325514a5e94b8aeaa7bb2c3458e85bd16554f6e5858b1b0b7a2ca295bc5bd256d074e0e9803aa7b32c945798adf163e2c6c9e6874522954f5e3878058a6574cac56f53d58f322cb29e9cb1d27a316f458653cf8f322c3a9e6c799163d47ae3bc91eaa79707f4150520b9a7e2e9a80ac0f9019240522f9c8110be6482c4f153c98ef607dc35e53c795e62ab46a28a92a78b156428752f383fe4bca9e1cafd06e62b4a9cecb29165e424c595878b165d4aee290939c9e132adc3388ab8991f0bcc616890925763c2464753c18aba15642518082a6f346e446a86008fdf142c88193790fdd4ca634393290e65383633c8e0ca77714244e653b78a12278a47ac9f914ea2d145728af911ea2b3a9dac195033e04aa970d2e1107620fc885874d07b62bfa9d4c39503e20cf296ec39525b94e7e92a930715a9482e281920aa5670b9423b4359a5660d629cccaeb221a2bfa9c9c0610a7231f2836c52b0c110d6666b835920d94ca650386bc9e7f0f6c6168909221a0ebc39d8f3ea60f0be44a6530595f2443457252eba5c620f2628c13b18a20b5a96cc26325790606349850b030136ae408814f1b5643fa95ec73310260f52956c80f066d4a8e40780df24d927462c789d0a543270c69f8d769a233444635462b971e18ac5ce884ea4eb16a495192179e9247ea909c26321fd3ad674a8eb4a3d718a442551e78a06381a8f1c0e11f590c566f9831515b5471e5c78852a31b0e542058625173e18ac0fd9306a2e746648d950af8c1627143328d870ac61f3282cc36f19dd1c4613581e280b301648c687109fcb1a540f14bd796b62c0c5eb8aee9f1f2c842428b249f032cbc2428b329ddf36e44254ec1814a0342723c86d10aa12040dc8c5c86033b54180887c9ab30c448574d4786220f4a694c7e91a523172699c1a31ddd348616183ce998f0bcc4554c7d8c0234843024a5b84b60f323f3d1fb20d909c68e1843d08f902ce1ca81fb0485016602c8d470166189413887e726524a8a428cd3326e509c602c80b30c4a16248c686011eda4e32059cd4701662d545a787991626463491c86e704e218f470c89c31a76326c59842718dce463402c8d470166187c5a3923914b62bb45898b2309622d545a78a85149228244358ec1157e0bcc63e89c3138236bc69d88ad1212356466382710aea1cec2668f3b10a131f63cc8d7927692ea646e900c94b7429c02c40b3a31a351c02c86e71c8e18f452d863d247231f496885890c4a30cc5d480b298fb4b443f3c5890c4a42943f38c7c9c8f463402c861f1f023e3c2e48e469f033e048c680590c3e3e3e2c4927525453e067f28b049ad722b42bb8b309ab3317c4a690590d49351e9c9805884cf0f641bc845a81cf2b841798ab280b3463437385d301ce01641338b4723c62d72133c05901ce463437385d304cd2ea64e18daf1a8e) (ReplayFast.packedGroup 6 0x24247e9541f9966331491c4e9193823d6a05fc607017e3a42a0ec9cf18e9503e0068011281d40a68148feca8370034008800f132d505e1bb8a8ea8230e9c704540f801e26b2752c36b17920c8c0f38ea4a80f16f45634b9f8e122e7a9fec70f0ff14f6e14d86bea79325f4451539f938235e29b6c899113a21f446880c903da0c9a97ec0b725f94a2e3c88eb4a3f30fa49fe50b39ee642ca6d3c8671b4d0bf617882fc9fa30c4c7e84b9986222e627d1c6ed1f4534663e0928a9993207468c4cc3a3f2330a4dfc86f137e3324609520d869603ec07c920c939742244e54d038852340a8adc14f22b51b1601986c4a13b024484e4edb80be3b6a870c64521c14d563878ebaa08300848204fd190263f426c9c3051b2540ce0089032a38b09ac8e2513b8e5244ea32cc65b0cb1469603191a4973309ac5cc53398dd601f2805c3052015081e33e82069b6710f46d94bb780c62eda807c5a5201d3a060d18e80a66b163c99c532f861a4d5298ec38f024d2da61798b6881670b94059528b8d820ee2507c777141d464e17993348b3f0c1c2cf4d198d223462670c589232511be2378ce09cc71a54731524d88a6508a487c68b2791145e28b890e96db0c5c5b6522187024a2a702c8211c092de640e8b78a10b0c1c84251838112460a866c5a521993fae3428feaa15b0f0491050a9832242a24efc49313bd3ff614f90ac9c4b023c04884628f271d9478842078f26081c3654c7d81424d9a05bc0b71c4a3ff466288670c3e493468a884b1bb231f45c752e38d0e1d94a0b5255884a35e476c929ea49f48e44a6523d9022163c5e95143a73e27027fecffd10ce02da862c4a10d2d405658b8af3152e3414564500d8a5a1e027fec0b703bf187c9268d1510960a7c0ef8dd9263a1052712c0b710ca389430f80569c4b02dc65c841110ca187c68a884b1bb231740b8816b0cd215bc6e04b9f90ca3c5c3b78e2510961a245cf829b052e371c7fe88009c7b20344164cc78646331c4764e25a3d61dbc6104d9595ea36162de8af09a13389458b4cf78a5a1ada669c1ff26dd32262c18d0897bb1a1c6c24ba583f2431205bc0b706b214be43a8e3c88932c745588ac916424cac54b879119ee209a17ec0cd06da2e920c2c791085e216c4e08909185a270c1ef8cd30c2e18540c240b78a5e0d6405b8aef16a22ccc58182fd08924fb46bc89c31a7e2f5c6448ad897af3414553839f0fdf49546064449966621c4647923d16290bf605b8b5116662c0c5928aef06b22b0417983d905fa112488f8aa719ba23b46028bd688932c0c5778ac107b20bcc592857716a2293456c842306d640545eb89c3139223c445688931b6a0f9443d42fd90e2002443880b715822ccc5928b510a5e0d64a0c8b0315b20dac57783d90aee2f74a138aa6816f0d642248c890a5e11248a183591b2a2b9c56f8ae1249e2b0c3f78adb08522bac3c8885b138230b48918979138634ec5108a5d13c202dc57486150e7e390447d86790e3e0fac17e82fb11422264471887d201a134462b4d9586b214bc22491431b2a2bec5798af5158a2e4c2bb82f9171a270447d87ef15f936561ac852f0892450c6ca87ef873a1fba92ac80b28393656a16942f25c649546ca879122954b8e1dc8d792296270c39d8d3105f222b43379008a2870d644388df3991e37ca785caf5152617145784df3a82201040ff839d218a093412482e10449323e1cf883488930d64224881b06f91126a14852f2256112464789e114ba2b9c510924f15b62aac5618429265d323e2e992e3191e2bec57f8af313ca298457a8ac5155a2e4c2bb8e2b1be6334c4e189c10c2e18546168909030b3dc453b8899117e23740c24c8fa5c61a1c1ac8f0b191e27c45978a6d14622b2c559879108460dac8a58ddb0e7623c435c81e517913c2e9718687225627f451e8a79163a2ae4568940f252a0dac54f8d031bb60e9c07888f117920c8c0f280c30d72049c0dd8ffe991f1a1c89583590ba6323c2bb8f0b157a276450c8a550f2235e48a58c1d13861cec3a987550c16185c45686b92206226433d867d03e6450c4c94f0b8ba6323c2bb92e322560d642e0936d101a10949ed87911af230744e0860b12123c2a9edca05148a2a049978ad4a6db10949fa8a8f13aa2854528932f86d6376c69f88ad0d8a40ea647d2e313da29a45168ab115924cbc590879119a60dac6ed914b0a4623c43aa936c889344ac22489e114ba2b9c510924f15b62aac5618ae908520dac9ed4449a25650a42248afb15e62bd45628b9315fa15dca0d8b8c889350a4a178449165e4f54a0f8b2c889311241ac9407074e323c4194449957a1124a0f8abaa85f2d2c5a683b9283d323e40683b9084a35e464789c0a85b2c745908b1f279a507e39f914aa80f501ca0f89fd147a29e4a1654298a5e0d644388eb9285150b655c940f153d2f761798cdd11da23c4455867925822f72a14c35910e244aca17942d15ce27f451e8a79163a2bec55c8ad125c6108c9fe9429153d50be8958b1715c227c45368a3115962bd455992e308464ff4a138a98a85b5064a14940715e650ae2e08a92a85321c4a13c3a710695096406880b0c0618248dc92cf0ee61adaa03d40728462b244ee8a59143a2b0c5548a8f281f1094a075423a8060dc45465407a256501c56f8aab158602645485407a5c6)))) (q (q (ReplayFast.packedGroup 6 0xdac9ff452f8d26295a208c50b04d601fa1ccc39910ea2e7a05bc0b70c9a192c5fc885f073221d431e896d2066104458e8b2b16822d445a6874d26a6270461685c1107a2a7c1eb81bf09020af423d441190be1044246cf811651104606c8f8f0aee2ff473b40d9a68e2b6205fd247016e192c31e9301017e104406c8afb16a234dc89a860b0e761234a17868703024cc428181ff1ecd10464338d2881b302dc325863d0a5e19e42468fed138230b406c881b070e1b1c5f585bd08222cb2363cb17160a1c3488f92b681b314bc24680b70c7a3fb44e08909185a270c69f88050c96193471587ef01b229b44f88af5166646fc621910d07b6448c79e82a30c2a2efc1d740d98c7a3fb44e18d3f0cf2192c2de8b0f0e1a03645818bd715b10366715863d1fda27044848c2d1386251469f88051e7a036433e867b13ca28945308ac515fe1b1c07c887d110642cc30a861711391b1e40185bb0d8e455a06cc909185a201479e88030cde18f42e98c43221a0f6c8918f3f0c16185439d83af07621ef40c093310d7204bc15185f90a0608040fc81d100ca020447188dd01b2027418480c1118e03c409d85bb00ce1b1c44c915713b914be05b864b0c7a12347f689c3138234ec6168a79103614bc5f585bd15ea2ccc59783db221a390439d8bdd16592fae5888b1515e20f6c8868e410e762c3c5eecd7f0d0e4b3c998452f962e2c842978b0494f3123405b863d1fda270461689c31a7e1fbc7088af516662cbc1ed91351c821cec596868712ff1c3480447efa02a0e7c38687ee891b21c43848df288231c345ee911f1bad02fe98080b70c7a104458e8b2b15f615dc2468b510c3e219c05f90a315a248e473b448d963a2d0405b8b2b0aee19343258eed14f227f451e863d1a6e44d430586150c2e1cec3a687450eb222645a68b4b10e2411c0c0808118ca027481f8cb288234c0405b863d1a721234208861f10ce212c851873b24720ee405f8e2b12fe218c5188af516522cbc5968acb13861ba417c8daf1a762fd47138bdf1c360b4c82040bf90ce187c42790231772428c05b864d10360e1c74e8dd7017d25fe2bb85bd1c5631bc431448d816e192c326863d091a2bd45998b29237e44d47c0873b0e8a21c459687ad27f9123605b8d390c96193431e848d0cde201433886790cf619f491c8af9169229d44fc8a391a6e44d42128f5b0c16185430b873b1382060461689091e7a22740288883130602743ad897f0f820c1c0f88f00891b34e42bb80b70c96193431e8e8f091a16f458a8fed138230b45f58ea1a68a2be25f5c81b20660f6c69b913524ee182c39d918503020b1c1658beb26664a6c07f8c7e891b123473b8ad9090a2b3a747cd39016e18f44388c651c2315dc73b94069a7302dc31e8af3162e2c6c2128e8f08222c847088d389d1f02dc326864b281e2bcc31e8b2527b23e3c89a88710f5a1cec9fe4e7785f23a3a6c1c1ff174a093412482bb044932de3438f5899672b9c5688ea126a531be7508ac6973f1c2441a485f9966331473b448da2864a9a224d2fd091a491c325863d10be4f74a0f866f062e19c433c8449173e2ff496483df0e1a3aec6fd8bb30f2221644e08c2d107a1ceca09933097fb19c49f34b9fa6aa4f9c38494191765217e325831710be187c4338d1510960a7c6ec841502e2475c5cf80572471217e402864b0c9a18f42e98fd310be27f453c8eed15f62d4415192951a6e44d442e86150c2e270461689091e7a4bfc5dfc8a111c6074242fc5d30c7a3f4c402866f0ce219e442f93e70e1a4b247f689c1185a270c478831707be35bc975873b0d7207942cd832690bf4f9c3849419258d1ee62de8b0e8afb1b14686448da5fa18f42468b1d16562b9c2bb82f31d2a22ac4e089650afa1ee45a88cb3198a32e45a08b4b27a62d323dccb1d165615dc3dc935528111ee657383df05e622ac4d88e95138229e44fe8a3d169a29dc75a883f22423dc442e85230f2a3aa22becf5b15f515ee3879426891b1234923452f8f22360a246d2fd0c96193431e85d305e614bc30f88671096213c39d857b1966331465c8c130f6e1454299857d10be29b45188b07165e2ca465b93d5165a338c258912d12ca359424684cd180a2efc43187b92739217e2bb93e11146253468c897312fa27042de8b0f28362c2c5e7886318de093c210820520a515f658b93cd17f219b4564932b037e218c54b89c306da482a2bdc8670c3e212c427829f062e376420a817123ae219c30f884f062e212c14f841502ae0f5c39d82f3173e1d7c2bd857d15ea2c1c59493d5084a12c437688631f42270a2bec577129a27042de8af1279e217a2bdc2f315e62c5c4f68a2d16364f3421288630012270c56488f11a7e22b41b58ba70b02160c752452fa5fa18f418b857b08924b2418b863d0af611242be8bfd0a5e4a2c3868b28a51715dc2de928b16212ff6179940d115625344d889c11ade448453b891f0c2a1d345228a0515024e822bec96d0af5112658b88750afa3e3c3868bfd1d7611222bed355257115ee17985d31fa6508c53689f114622bd45998d37084a0f6430a86171eb6270c4e088f1115a30b4484857d0af6165c79e83af064e22740e38882a84715dc179894d138216f47ad8af0a7fb0b849fe4fd385e62bcc53489ed164a0f6469b8425226a3d6c29189c1185a) (q (ReplayFast.packedGroup 6 0x1e2442d9269138230b441e935d87ae167a934c85b138627046d78c2d1a6a2e24750cea115f537ce2428af880f7164494d88110832385c0a385ff257e3e84109807a94230c2c2978f4d2536053c9d886090a12410208fc411023e46e49ae8df3089e2844408927d03ee49a2508c11f0c3a2844208935d1be6113c0448d13084246e45d1934b0d12205c1e386090e1a4b3c3304df394224d74210811f237218741858df31022163c2c885f51a32097c0fb83d31ffa3d9a6f9d35d0842047c30e860b177e28445d18df3254a3a3e4e189c11a7630b470e92ef19be48c26f9c3871be63a3a9aec11f2372182c5088bbf276212dc5d1827523da1a2440b82ef060a1c340fe86b90e760ee48588e1f246a4e1c33c82db10764cae4db8f7b1a762b2c6a8d04f158d0b6e5998b25162a15dc3788f1e823f28442088bab2656204408f84211a320b6c22781f324d10b6e5df8bab084234642c784db102a20443db92571aa2051c2ff83bd06ae15ac03281f705b63d9c39d90b187724a6442d4d5197562efc30292cf0a9a13ec6a8805f04be07dc1e98f6706623e826a8c0650f061af433281d502e20f4a68cc58f0aea35444cc8997003226bc68c9229099e1bc46f4411fa656163c26d8815175628443db8411177e047c8f690b1028e17fc9ae83cd04be0994032800f0ad60d5a9aec58f10224d7420f89711f42018c7b3535d902a2044708512595fe2b1457e8f7b1c8142c6302901107aa4b3c13281d5001e42c427d8782823f163c26d88151756047c0a385ff224a4cb41ab856b00ca12f412f81f7079a0a7c858532d902a4cb49b0921f87263982892c58f250e449208fc8151756181480883d5243e09940ec800f118e34a42a68105023e1992995cbab14222e8c9958d2b04ea1a249a9c421269726644cb8019130a26bc26793478de2414a995ca1117464b6c5d591ed0d124af690a870d0cc147b64cc8997003226144d789a7133e44b626786f1225909d65d1830b1a561a2413a91ec94231a1c508862123723ffc9dc931504c64c3c5d185090bee142c95e93b101021ef2508c6871756440c508932b028e17fc7ff92bea657284440a823b220612f45d58687082218142848573245a4be4227925d1a423ffc0b88664a61b017422e52f98d0e0f545d0c729174148b640a922d24ae0e447c7522d8832449601c93609423440c5d586872456180c72a8ba319320f2c3b4912488232efc043814d14221044405880d101e180c304860b0c3a46e44e392cf032a02f4330933f25b24b2487f92651ef620ea87fd30f04c63ff41e946618d760a7435b4411977e28440a68661267e4b649648411146648e41dc8f7b24ee20ec1eb860b17564d2c301938309fe15d440a806100fe0f3c1e981d5084237c442d89c31b5e22b41788d349ef726dc4d88d3b180a3874479c3b911e517ce0a6930d269510463308087010a1ef45df8a7919ee3dec20885f30c3a18848dc8f4d04c64a6c87f915b218e03ba208ca79029a2eac91686031d02104440a91c507a53dee5df8cf714f2198499f92c914224b6404380850f7a3dec30585f323723d34131929b21fe456c06a83d7018636527bdc195010e48b47bd86649b2b4cfc6ca883f136e36bc7b58d34a5b303645684f6b85e20dac7b14cf794f205349d8841900fd29e6042808714f119865df8a1125fa4b640a680870e1a20b467b86610c3a46e468981fd020e48f40d286091ed6143c34486ba99ef05349a5860327064b3c4088cf6a5b3021c04287bd029a08ec97c81b1032a3ffc96c8064a61b19942939382a5fb0e9c72252f9810e02143de814d0d0e08ec2b986650c4246e47ff8263261e4af2508c14d0616111c46383d520224ec41e7810123724854508807f082207649c1807b00c2107a5dfc8670c3e34545df8e070a66198a96fc06100be1e1a963c70910594ade5008a4114fa229a945c9f9147229d445352638a721e0a705d1ab079921ce1d188731c15482e1d18e44a3f34be44d8441b889a106a10bc2e1042e092a5d1c68b1745348669083d29e9b0c447a65157952e2c94558915187d22f628a1c2f123f1360e386839d1b0538261c88e08a25b10a48294de587722d0457c8b45159e2c2c21486f11bc943ae185844521d5414e96f8c089bcb2d045a18de5181133be1b58ceea08f0bc4546486190c2387c4308e19270d35165548ad315a22a3c70c8c291a894106222844720653f4e6ae92a69f430a7c20f462b8c562efa7c7c03900760d8a7c0c6871ac63d643034f639ec620fa73bc509250e181a11dc23b1ced3d660a38ffe9cef1a1c3b385031cee4a1c998423b8ece08ea430c3b910c13d5e0a788111b56182428190c69e7f018402f87829e03017c1008bd49b27431c03281471b253a3e18290c721920cdc10093f71b2537ce1cf8df29cef1a1c3b3850324e24cc46b1930d09f218240a792be9c231c341ce90c29be70c1486390c9066e080406f80649baf1a1c18281f904d648743b4876722e135fe35e811d0d7134e6808826e9a53206c185835e89a313449ae4cb7840a3d5a659c81b18df0e447224beb8e1232da2bec2f106d615f43634bdd85e222b25ebd1eb1c0d0b4616887ce977f212c931884c973f2ae455b9151158129e6285823094af142c39c48c790360c2c1c883608fdf217442c84210f1239fa363c2f10852) (ReplayFast.packedGroup 6 0x4cfc93292d9094212341518861118e264c6ad85771386270418283d70c2a25346d78d3b12f2348417d85c10f7238740a3814f0bf617f4208871d0e3e0fac6f8825703ca238c496865b1016265c0f8929a932f48e424184a309ea12942a186a71bc9196e1cf888f1066196c11e90dc8f6f00ac31e84c10f6e01ec0eb864b09ba219c427884b080a1004703852d21e628fc07689971892202c4068e8b0c0e0ef41e183a7106a04a41208233246600da4cbd285132e270c4304997a57236bc5d98dfb19c621464ff8b06898301ec0eb802b0c9a192c31e85f520664cfc13492c9091a18ac18285c108220e7c260880b10a2431c8b890c9053a42da428c30500c6140c9df87390e763ccc7198992898300ac31e81d700f617d499f92c90c5612342e08411073e0c14326852f0982223c32b865b1066437411e924321920f5c9c8873b132518ae96c933f254e12344e189c10aee36bc6168d3505e222b45fe8afb16822e2c5a6407b83ae00ac326864b0c7a206c03d862b20664cfc820926525924614463462b80f600ac433884f10963a74703852d0616206c326864b10a2181c1de8ff880f70c2c40d81d70056192c29785f5208201ec6d08695241117d6433862a83af00ac31e86990bea075c405880f1036265c70885048f731ee458f450589424a9c28288c713862724698852322ee20e44788d3f11260bc4892842920760dac5e481c508ba4e945fd828b03da05848e4499783ae206c407880d101617d4015864d0c7a3e0496785fd25f2113c92e8d210e760f5c4c9d2a7138230b441e92ca83af17d4015864d0c7a4bf40208c6f03ae360c9c589c1185a48fc95c8505118e20e44c2cdfb1c822eca463d38b1386270469d8c2d2511075e11d81d7060a375c9d38c9924fa113a428c58f0b22290c99a842124ae4d2a34bc30b102e1a245d1935304e917d64338bd7109d075e2fa8c991e9a3e04189850b03ad17d62c785910bf617e40eb8bd11e66106203dc02b0c9a192c1858d2b1eaa14bc2fd922c80572efc015887500f617d499f926525921a5c305861d238620ec4d88c05254a10847df4697977e17d499f802b1f9e31fc24645f5805621d42fa8697237220a61d1870d05ca07f475d86c58082093234bc80d2651197633086b70a5a01922fad20b005512de5578a8d0b8a2aca16dcacb158e1714547411f95b22b041788b5116b62d5c947867905b501ee0158bbf023e17d499f92c90c1618748dc91c3242612dc21f843d20661974408869500f51976210930f276e1cec3c48c26896f46e49098e17096e01ea2facbbf023e4cfc964802b10ea2eac881929b0bea10fc21e90330a122f442a98669037e17de20885c1091b123459545f59756440c94d831117c64ecc70b85331e81136e1788a8a88232a7c55184851539047e01588750476047c208850922a910468818bab0d0e4afc7ac8604823f08ec343862123723ffc131930f262a17dc5b0402b977e1044015880d1036047c99f92d92592136c932923907720d5c9528f7b138220ec4bc860b0c0213ac38e8b4b16a612145a144db901e203440584db0c3a46e413185f51e66113c98790ff2276278a2fac80f10164e6c4e38ffd0bee1cda26dcbab0c0248ac72a807b001e2e6485d829b2439047e015881b101e20344058411177e047c26d8015029e4ec45d58609089e1874044850e89b72efc208802b10162034407881b023e0cc430092cf09b617d400b880b03f220a45e945f5a59e13ac25085050bea42c4952873b1a6220e44e186bd224a23c469d81e5179248c22fac3b91c3e48d49c386790e7e1c744bd897d1a7626e494444db977e00ac40d841110162034407811f0662136c8f643318c16187431091b90a0a0804198450589423a3c9528e1f246a4e1c9958d7289b7203440592db257912865998b5116b62c545818b57225a2b6208fc11f089e49743b481e1a372395208fc23b27624e6c9d3811f03ae10640a38fff12e23d9a0ebc993135a26744cf89970032006c0168985135e269c48986f10f22133c2bb84290d8e1b146f3411f8a16440c8dc8ffd262900ae2088bbf023e4cfc964802b25b207849328f7b24ee20ec1eb860b17560d5c85881d70b3e34620ebc3051756180c30081471be2205c0eb90c483c34b6499f92c903c2204440a858f0b224a6c13584a11e66113c39c91c50bfe3482250c5910b1e204420c8e7f1c2e17fc3c483d7257e1cec41e89b1180a216c1abce1f246a10a46f941e1a67e4b247a6807b0626053c9d88bab102e10843058dab1eae0f5c6ca80c3018203c441f89b7136236bc69f8c051a6a33bc5c9885a80f74a6c349850b2206187426289e313a24f0426e402b977e047c99f92c9082201ec3db9265077207842c78591253600ac21090b110b62704616935d24ed00ae2c8802b0bfe17d41ab402b86160f540ec88c7005634a21abc58f09b61644408830b0c0a051c99683570ad6019412f83cd0536084c6ac41e180f62efc08f83b924ca4cfc96484111a56078421084452162216c1c389c1185a49dc41d83d70c1628dc30085050d2d0786695807b023e21445df87b706161044250929b03c207741ea8367243e34a2250c49d0942182430083911ff20d841ab8e610cba3a7203dc30b177e047c99f92c90a5e28444088591253609ac03d84212082142495f87390e76))) (q (ReplayFast.packedGroup 6 0x1984077887523863efa077cbbf0efa499401588190dba0afc3c491b904b6182c5c389c713260f3415082ef061607949018a790082092c1b480ef246e42ac41d89b71b5e23c49e383e9157a2ac455d8ce3155d03be077883f0c7626dc47883211b124f1a077c0ef15b129e61d393ea932700ac40c808513250d5615f8355048a0e9c0204993a15a205a0f0cb110f1a2c3a01fc1e1002e004c01f802a8bfb136436d41e180561c1c5df802b10322e1c2fe81e114f22d0c9d88993146e1da428580110f6a278a53cc02b10322e1c53c937300fd2e660a78b9917552656030899486a7206436f835310652e862848ba0976719cc3c68a4297431ecc5e84b99a0da344a5c3c58f0b2228da5a1c80718d22ef436e4a8b9a42456a535c2cb0f75296e26c899694871c749bd885a947f16449b94a37807600f43704a118c02180c0a68807093200f24ffc4d7170d271e1828bc6935f21a473449ad90d2349a4d3c3112481267e9268cfa933b2adc1788ace93274ec467b906f0022003c01e8992932f1b8436d82c90f75264e8ed8d5e930b2c843c68b1e91e7206478e8d5f03b24e12403c6e11bee1b6a01fc7071032136401f880683a71a1426c81d317a5231e2ac85550db5217e36e855d0dc1074e0e986e0900f136401d86e08f734934a0b47b7a79e2c3234bc8710af5196e1cc90aa8c570e4487545fd80c6187472a441188222a9a2f9c8f30731112633c871e87334d1457d42fd85e23a32077cb0308520bf205fd3f3171217ba05bc313190d00ae410802b01de112405f9301073202dc92340ef805625b407744c187ae1286711885c85bb203c4058269190908463c4863a83832b2ca038ac881df00ac438870f05ba00ac853887100121c3ca1381c10c96193410882e1008203bc26084211e66481416193fd1c2a091c39d829d105a0194407814707a60f5c2508af315922c945588d091b4912862f984a105f917ce63f8aca89831c3c8538871098220b22f6c29d04051306170870f101e0d549fe8e150bda203c80983d504d24092108d1bf18fe503a0e0c02b10e21c3ca1380410012070404282e109820e74125824d240a08440fd93b1010246e490a44c180560704170808510e21c3ca138041001203bc85384c11e6648149fe8e15048e0a748dc87851c7a3952260c02b038221c438794270082429c260882c8be303dc54944c185c21c3c407835527fa385426085ed828e01947d08a5a898320344e3860286ab021404482c51bee0f541e68247028e25c20e0c02b10e21c3c0e082dd873a20d20e0c02b10e21c3ca1380410012429c16e844f06aa15bc0e0862123720b9c4c78293053a3e841238a6b07990b76015808705ba065426087bf029a1c3c85388710be620b431091b9101e0b9c3fc82931f420f4a260c02b05ba10840a688710e1e509c00490a709822034407860326f2182c13183d307ae141417e84a115e62ac46848dac894331fc2504505959631fc56444c1a12e00aa250c9f114da28c457a8ab322862a6217ecb33164a2b0417e8aa685bb0534438870f284e002485393b1020e06940d8901310590a8e8df941b0b7a503a077c2a30c9a192c077802b0e12429c43894270082360c1aa82e118f212840a382dd07ae3484407882c85bb00ac85380ef0546193432588710e12509c0208d8306aa0b74170863d0a0a1304799920527fa092c123873b0bd9130601590a701de0a8c31e88710e12509c0208d830c9a192c1aa82dd0a0a0b8463c84a1028e1884260873b17ce202c406880f0c0e0f5496782c10d76092c2f6c1e506d217b440288070be227b45348a2d15e62b243638ab08be34fc417885ef951a170455945ed8a0a17b45798ac90852455c64645ed9a8a17b455991e1153117b6a15857708521704a108a9e8a0b2c0c56c84291a81130643893fd058a41fc40783d485bb1d74343904a854703bc01582a305ba0224227856f0e1221c4a1381c10c4246e43bf82e7131d0706334938f0382180c0b88e4285bb00ac15180ef214e0b743848871284e01046c1835505c231e42508621028e3702250c2e10e121dfc03293fd03fa37dc12343559d6e43548df940f213e40f404c8f3885bb21c45f5875d277a32fc7ef84bc85471c24438814d284a20b2077c02b0e1221c475c402b904200ac22480bf26022fe407780b710be047e5728ae715d6121457740ef9042112405f9301066201ee0208d82805700ac325864d00f621d407786550c3a187c8dc811f105240ca08fc2dd04e103be015864b0c9a01ec5fc88751a4e03bc819933f087a4b24246811f0b82104208fc8751d760e940df90dd048211fa077c07b10ea349c0158bf90c7a03bc19883551b6610f443a811f05460e8c9a143558c9a192c8df941b0b8a40f2198c70d1d750a8e1eb846d0e1a3aec9c589c1185a261211dc3a5037e4372077c07b005603bc11d91c30d0e20344078f81259e17f45d083d281df482c03dc02b0c9a192c31e807b0c1617c430f91b901de40cc99f92c905463f4c31583d7060a3482151c30b20824042077c07b0c3e46e401586530c4218742f785f10bda1934325863d0d3203bc0eb850506620c148638d210019075e34382631ffe1cda077c81b06163a74632883119324044077835501821a5a03dc02b0c961374326863d0756174c0eb807b098248e41dc87b72066) (q (ReplayFast.packedGroup 6 0x110c5de4ff99026205425143ad81aa0eb27efc48516752e5e5ac8b4f172e2d527e8c0b300c936c62bc8577164d1d1e77391f100c90c6662f90fd03ce1d1c61686731b6233fc95d831907e2253444e8ecf1e5d3efe42585330cd919ae2a9855f0cd53ec6072839f235e04b27c0c867109a212c31990229ef70c1419b90c901ca0a740324d5f90321a1437f885f1abd3dce407881325053dae1bb8429280235da7a5cac314ee2aa20edc1db101e2054409885f0dba1ed43928f4b001d3d9e0ba8c3c97e310a45f8918a9eb336ac5914f578ce61cf49138d229c672b1457c8a9305f238ca1b8c37115493d560089078919705fc0ac88ca9e3b2a4426d8aaa9e0f1bcc5784eb98e921d2c44e4e8f8b7e2dec59549998022003400789989d1b1d4c8334e8b83f21ae2734c56905aa23ac49c4e5583da0ca2721c7071a3938f624c84d89c672bd457e8ba70ce64062711c6850dfa1b6a705c39b048937ce09d81c70769379e7b9930321653796565836f1565375e56a836f1579370609d83b4851f07e45c3426f851e09ba6d9c21b23dd0ab615683ae97432e645ac8b450df22c425cccba117322c4a6d5cb1309622d1a6cac3db23612e8637a8ba09b132f540fe80649abf1a1481a4be997d22c3437c8b40978b213c5e2884a9abb37bc85f4d45962e2c845829039163934e610e82cc980f0b846034c73969231cc5a84b6396da2d8c55f4d359a9245a45464d3183fa0912694c2cf132134665ab86731691345634786910101344e55d8abd1c822b0215cc2b9140d342656e8ae51f462b8267bca072679332e644894c997f18943b6937e990f2fa4343875d201131e617381fb049931be5788379155d2ff6020824683ef1a2c0fb86b897d31bac3798b0a97c71bbc85e4bd7987a0194429829b0d710f0e1e18bbb10a52f36173824d053a1fea5e4c47b199611fa5e2c44b1f612efe810884e97431bec5854b998dee2d1a5b8c68f0d2201fa53cc6b3023929ae9328c2d12f229ac93b8dd3178a4c12535cb5b16ae424c5a44a5b95de4a7c5814a3f96aa2d1c3a28b5c942308648f749ffa3860f324e3c4991475269e3478816933f0c3492042ed84360bb24c9c3e91ed523ce06b85aa90a3162486c80e3073e45cc1cf8b71023a20ca414cf6d0e6a1abe7b686af0e711f7e1ce83fc8d4f1abc08e4653800e4e322fdc7b5214117d626c88068ab7086c1c890cb1b75077e43381de898b231c24c880686fb2064383837c817f1ed439c403d807a00ec0408a370dbe1a343dd40b7805600fc05f868f0d221a3405b814d0346131205bc02b18ce02da2aac0ed00550b0669f8cee816f00ac383802b017e1a34348868f007e192c26c80b718d229ac36f40b78aaa46dc36f8081058202da2aacf07058a02dc04044c5810a01fc1898274857f357442c40bf80561c1c0158819185600fc0158819017e1c0c11882bf179a193400743558e763ba21a9cb0308522b6215fc02b017e00fc32688190e0608c45a182bf146e003418d80b6857f2064381823100221ec415f887106a61ffa118c55b0abe1b6a05fc03f005620641188a3f017e005c18892410bf6131404281a308321eec26c88f2817f00ac40c80bf147e0d542c785f526b10d5605f803f0c9a17d40158819147e205c9ac88670c3e345470390ad09fe181a05fc231007e00ac40c80bf102a163c2fd8355098a02140d183d5083207643dd9034898b2064007826507aa0b2c9354355817e00ac40c8707170d02fe01589a700561c1c05f42a1907620fc3a690aa84eb34e41ea40bf8056271c118803f103219344038b4306aa131418d82a1016e09d401e881709220bbc35d86b703ca1cec05f92fd246d02fe31e8e4525fa0da405f44c58f6a09a439c80b70a1600f21aac64d1d8a003451b42a1805600fc326881904624b5431582a0857f0afc15d86dc86a7195c416431b85820b1436e42a1807e1df4932802b0c9a206411892d51686201c4e3863d043245fc15f82c5016e00f4248849906360bbc1a98607028e0f04150882f284e0da4020923706aa091a150c63d0056206432b8833272e0da41d38065246e0a841aac1e5017f27ec4e189c111e230b49e380bf17122ac21a9c65310590c6e1628e0b06a908c601f802b1032156c2af87070db500fe015881917d200ac076802b007e1a34348868f102208c45cc808100fe1eec38391b6846300ac01f86910d1e204404380890106053c9d88609089e15642aa870706a500fe015803f04621c0c43887af0ade1ffc3fb82990fbd08c601587070461096e5c48af0846308c4015803f1032085442f423f89622142118c02b007e08c438392870056206446386010c1218748dc814f0106135c2518829098908c6015803f250e08c45df8819047e1bfc3be811d13fe3f4440b423f977e00ac01f9287138e021c40c885f118e1804304861d2372053c62c808309ae128c40c86db0f12182c102821b0216205c53c82ef246e010426281fd0d721cec14c883b049a26dc1b48d3f047e31fc565899f15e908fe11f8b16849736bc353831b115908c65d085090f664eec94391b90c0100fe015881917d200fa077c2630ec61cca076c8751cd100fe0158707005620640768017007e296a076c02b0e0e00fc0158819170e265c4e38b99007a284424884990c3a18848dc82310c1203b40428b430432) (ReplayFast.packedGroup 6 0x78c251877d0e4e169c40686e509b24e047a044a38e0a0bac122446f81ba16342d6407f80fe0202196c81d239e4702195c03b072a0cdc19a80dd03e206be040803b00a614dc29c807f8b16169a029c3951cfa3b9c479403b872a204c4078307061200ec51b807f00a606bc25c8537204a1d1c071832d094506be029803b00fe20541ca8d7b0efa0bac0d785390b5a038c19686c4835f014c01d807f1af61df481283950e8e0194071804118f1014e01d807f101e0c241838813146e0e5461980531af6112c19587810e8e0a7407181af0f01014e1ca84b90a6e112c3c08747053a038c251403b872a1c14380803b0a6e11bc029844b0e8e038c8668c0a80a7151c029446f8e0214dc25f87050efa423c50d80530daa038c02080b2807700ec195c5390bf500ee380870506120c0c1828307102a0e54773803b0efa112c3c0832b0e8e0b94071804101661b5c7fc846f0a2246342d3446f9f1221bc23c403b8e0e0c241818305060e1cec02980e501c62e3c032804101661b5c01d89d108de17ee40a85a688df182c7028b5d167a2b5c5768b31107618fca0e407f80a60cb4183880f01ca2e3c07180dd0d1a0e5451b84a300fe11ba251c53708df01940d7c041195d01fe407868d0bf62054031852d212a128c36c80410491014e346807f08de1b4c40785fb00a6467c0d746d3872a0cdc96e8ffd0d5f14dc2d6446f901a20542c6858b20ca07c451b41af872a466497692dd0f0e1ea484a405380fe0e548cc868d0eca2e3c029876b1bbe32c419e92ad27523dec40a83090656281c2d684910d5e1b843d982271bee06bc0bd819b08ed01fe1ca91991c5a11bc03f8b8f00a61dac6ef9221067a05ec7bd823908ee066c228407f9c5a1c04382839523321a349f4878713ee14dc3d986d30b5a003450f88150b1641940f8807e9c5b1c04382839523321a3404487b5043238b49f487870a6e16b4406858b206938b68cc868d00a61dac6ef8cb1255a20543728faf0b5911be382870122b60e5400687b313ee2e3c029846f1962059c9d48d6106120cac2838e2c93ef1c04382839523321a349f48787212a14dc83285ad03e220342c6858b13ed456e1ca9199035e2e3c3a393e90a6e16ba8abc06120464a8a8aad1c3087e11f289dc81d04361c147f951339646183c59e47b18f621ebc00650f789ca1f327f9c68d1fe53bee87b8efb225b31fc54c50f79b62370c8d44efb8b82266c77d50d595322c1c2e58b16a13f0afc5ae506d95c20be4565503d81ca019281ccc05172231d42dc8d9aa017038c4f74f5595f21be45784a53806200cc5298a1c856f216415b885c98970e846254f3991be21fc796c13726cd3bb62bf8f1e9d6f40e461e8635080a213a696c4731595323e4068c8f21b2038c8999194990b1a1c3b289db90961adc29a8c208f8b0e4456944638f8a118a4cdc02910ce26641eb802d1b86276c47685cb15ba266c57849db99ba136c562499b9722172c5638d05160d266642786351cad258e8738ab292c314dc2d349138112113a2a3c0e5171d106e7fb85ae8803169c2d485370dc5020e4338401109e020c20d849b8c4a02da041c401109a213c29c83050026020c72b8065201602c48d2441b880221344278539060a276c1498065010705dc4f340818106020403f800c85474ed4227428d9d66126c370412996161cf4587405799021e8c2a386ce805b00b481c403d86f2376a01bc70512c100b65ce906c80371c343b2904125c500461788f6a801f18bc02b400d801e40f40068f550d2e266a007d1bf0b8a506a006c99b237e506c796803d0b8a40f4433887521aa3adc146909f05460044007800d122600dc00d802d21ee04a407180c302563ce2146c011001e003440d8f8f0616106a095c42906d60bc47b4403d9e5a506c3e0899b054600f4008800f001a00dc87b8d2d106a20c4405880f1036206484f8eed0f7a46fc26785c5207a04ac094823b01c6069c0618eb7089e3ce4214836b20a6266467589630e1a0a346425125a3fa475a796d41b237e171481e83a7133527be31785a8933727bc796403d807a3bb44cd8f2d0de6506a4cdc03d1dda003c008800d13360064378941a9337506c8df85c50d2e40f201ec6e7001e004400689ef13362064416887110321b9c008800d001e00f287fcebb10ea4e4c7a443bf8c7e1e441df467f8b0219fc4a6428d851a022c12150c38606430a05ec81b1d7606fc9aa823b010e02f2879c2b50b511e6e278879b0e3930c6618882297db3ff40bc86930a6a124c5f68064a1cb162c25c85ad1ffa1af2864c5a71096213c29b8c1294f329e488050c5834204aa80ec5350b513ece7d9901c8bfb271c5b888c70bf92dc63488b711a2a020c8db50bf87a60f340cd8f329c6710841e68e2a9c032bd42bb8e329b6338046d88b169d071e2418a4e2b9c564cea1a7ce8325e20d3a85eca2b164d42de566842915ed38066d88e00a167288c03250b19606183c57950ad955e2da456e4ceb85e233aa855d3ed10b142865b49365142541fe80890e5079d41e63178bbe9def323421482c18582270a675c3d91dee33aa479d34900c91d3e2c688f280f31d3c03c506d909e1db46ee506783ca0ca2820c8672073213442584031bb940ce340894c9ed30fa47b4502190321c1c41750138e0e156a287c8c70a1d2ef63428c6d16f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef44d7802a81d33ef401589af1f7a00ac0cb84c5103202dc07486ff03a630f46cc8bd710a61ae440b828f1bb1074e7de802b01d21bfc0cb8819016e074c11881de83a713147de802b01d21eec00b86ff1032074a3ddc6ff032e20643dd444b9f7a00ac37f881908961eee5c3860702d6219c78b444b8dfe07d600b8e3c81d308947de80b701d2219c5e241978d1e1a4404040e9844a03a4030844b274503a62628fbd0056206405b8d9901d202042c789a681d33ef4074802b098a02dc6cc924103ea01947c088670a66065a296c39d16e513168c782251f7a00ac40c852d098a1bfc3c0829f20f9131626289c716e2143a262c5590f764f140428d1509893f6e0ba829b066610527decfbd271a403c7934fc38b1249d2353c6a710653ef64338faf8ca602da75bc8671d6d3c761128a2b15a933ee178836b0f2233ea750cea116053c6e40a881120253bee3aa83eb20552f6e54d8a9517b62a72777c13f07a9151655e8545156d38f634591f29b8f4934a018aac84471a3416182231c7a02fa6d3c2251b4e20c26becb0d153e17145954cd58c66304a667cb370af22c72660cb090af22c1263fca970af22a6a112c70f044924b6565857f1599219666a862f1dde27ba417d0d50eef31fc95c44df8b962b1a11ac087010a1efa112ce2d044a1d7c4328777214a20bc26f8009225608d44278db91842206491c802b1b62202447f8c1518ba103c0b883d7125a405463f87eb156618f477d4c21901a16a2060c0c1010124b65618f1d15bd040e78d8ab68073040c01c4777844a1ddc11a875f19810a5e21792b0844b21944258633105e206c40c8c2110ca212c426817900ca0a4414d82970ff2263c30f82251259276e595863f166d24b634b8bfc844b0aec11287bf002e35f2417c865105908d643287090ede24b44ed880b105e212c4268179052e019429a82351b8d276e3b7870910ca276a496c76f0e122194400892d0e123086432907a925b333c61042bb85920aec3fc4545955e338c55845178a8a095c471892d00ee190c28b4f8f837e21dc2404f7b89721af2791caeb16762cbc31f8f5a9a0318bc6804ec78d1a436a751c86f10a939f62ac89de9333428c4cc8ffd1f01391e2148aac9c5b219ca1349339266178a68ec70d1a3935d63428d749be30c1c18480809b772134427877b1bb92f36405880f1c211976950885a86271bfc32e42498626020207fc21b0e0a36ec786819f2196472c89386910dbe03fc87c8041179a080c1244d47871e4792658c0170d223aca657c9df0ab21cca15cc7f70ff215bc4ef82b90e691eb63d587ad001928ae4338e9c92273ef441d47dd8ce219dc10747db810e244a3ecc8191d451f5e55a8aad15522acc558863f0c1e454a2f6ca2b15ee369456644a990fe12a444d43658eba1d7c39d84210f121eb439387ab0f521f5c3ec87dd001a066c0ca8caf1a8e1f6c5a48b511c5a391c1b286e1044a17b41228df11961391e0ca84811c8e0e8c5ae4e4787423f6a716ce09183e0d92704c30507a51f6e3d687ab0fb600326f8c3a717f9351e210873b0f121f5c3ec87dd0fb6351a6bdc85b139e4baa3edc19503461e2439d8421184e182c3ed4d4796922d440048cb18ce22d7442d86eb138636bc69d8c5517be1b2c41181e5040a0da41224caf832a068c63ccffd0fb531664088c258e66156439b4c198e661ce4296850c85fb0bf46464c0b834600325d5c44521052dd607081790b5128de0438089089927de1788abc93a32c4458a8b0b090a2c32479c3d3079a066c22747f3874e39323b6c79108e51dae40d8e088cb70eb42d48f2301b7036c040449fa2062eac0404233890a48ec638422b87d2196a096c8712716447c438830b10361db4015885d10b21fbc210878906be0d8407880ff1b620204349928d093e1cc439d8e45046608ac99f848d13c601840968df107ae1dac41e89b7128a4b143c893d08ed742ac5a8412d8ed604b44ca90a9079d1db6185881b148e21743f784211f1e03fc1b0476b98b241fa3a3c58f18311b861358d468db31e94218885a8daf19ec76346d58fe62d72369cfc315450b36006821f0d3a1ed416646c5897e2dd404044519c0a4b5a1d6d1952301064e0c98664872f1ae435b82010976019211cc0e5036718c42d441af8f1a2a820aad08913f1049621f83cc822f1ecc3da800c816710fc006407f872a102c03f83ad022e02cc3b58b8f0eda06e48ab80df072e0cf49d49221060a0c2404081b3108605ec092847721a2066c22881550a1602fa092c2df047208dc0d78199024906ce240847b05be08e411b9045035d045e205839505d621b462e8c1f02e6391a059c86f072a01fc1d6840b01660c0c10d91bd238248849b78117219608e424040b380fe102c1ca86c50e02112c3698305190614e43a3806505ca120423c812103663e2463480b28da71b141ca807f08160cd411c8f9c875b204c3478691075a32c2362c07f0d8a0a740ff87810a72320a362c40b072a0cf406f8c830a720194172824d024212022a3c6dd10be1eea03fc03b00fe4da2237c5910b1e02020d7c68d001a1314817407f90321c1c2a3403b872a00ec02985370a7211bc0d7840b066a07c403f454790d23092288c86f036e457423d432b8f1a2d620d7c03b00a614dc29c846f1af614cc1ca832b035e005c10a81f10d22) (q (ReplayFast.packedGroup 6 0x2c92184c24924fa181a124c41923a22f4211dc73b0a161ca411983d507a6108426041799ffe051c3b485892366181c285872904660f4c9078c46807f3ffc0a3823b0dc205e430285090eca1d743b4927f007e1d9c8e188790ae63b6a11dcfff028e1d1c1198769093e08ec0408ffd02ee1644545423b893e4a1c284860902da053c03284f9010108ce188824882e70f5c833407f88760fec693807f109904b6401883b0b2a1a8203fc53908f611e40b9829900c90066205807f1099001e9f1812d15aa006455e800715fe08cc59d8a81148a28147d680c302562d6c43386528467006455e812d15aa001c57f87f3169a2a045228a0504662cbc2bf863f254e270c69f8e2d0afa2d6a119c007003204b43f98aff15aa10a455e82f1169a2cbc2bf802713821c347448b44800f3f3475d8b2f000e08cc2528b110fe62d3411d8b3b023a4b4c39d8b450efa1ba43c4912e84772cbc00c8abd000e08cc0968ad505e21fcc5a6857f047619c43868b44817b0e9405e423b8dce2c445a68b2f10163c7c3c483b90e1a187a003c3a5046604b456a8019157a0bc458887f3169a21a474b8007106a2cbc5a983b916761b9c2bf9336817b06fc11d90c5017908ce11985a7144616ac30580c3066618bc1848b5a86671c3497e880b0cc2468c35b430980322af40968ad50666264c57f4233874e04b456a8019157a0bc43f98b4d150229145028575101a16244188e45165e2cec5a2867104662d6c19986c715fd08ce434923521cd00660718233061216ac40a8018861308cc071839f16221fcc5a684a5061220544078307206e436460680810a6a0d1c19e83d7108e2fb45ad8b5327f639145a2434783f608f47d880648613038c1cf8a7f204e14b40fd8081092a12d45ba80648467004c00a83090b1a1d3c53d90d903fe14d436240198b1614b400c412d965e3a7443a8b110fe62d34267823310360e4c41986e71d3a2bfc5159101167618fc09689c31a7630245a9870d068d04b65158aff07261fcc0968f228467206c1c988330e1a08ca1acc0e325cd08ce19f8f1d168a1fcc59784a516222d341199265077244ba119c7f310360e4c41983330b462bfc5ad8f6d168a2cbc3ba8d2b046618f431f83588eeb289c87680d7203908ce5888b4d099e1bb457584251a6e08cc3058ef5167508ce2bf8671004e439c4e182ef128a34ec2dd8b950465168e5ad839310361fcc5a68b450ce22c443768575102a16342c4858b0b462cbc59d84bf003214b4267863f00c226540a58213157a108468f902920a6040494b8b5302a61b821a3c7f307262d6c5888b4d22021d3c59d8a27165e133c31f857f068e20542c580190296084c2108d1f004e03c431ccf6113850d1e2d3860b1a6e34ac94b4333868e0ccc75d461f9eda18e21a3c3a50fe62d345a2867116221bb44348c111d2e3a743298b2f07721dd456a8b3b13ee3bb2199c33310ea323c624433396b61fcc5a68b450ce22c443768abd0c3e0bc47e6880d104a2cbc26781bf06662cec31f857f21ce25344a1896f0b760d1c11943338666186c880922b22491ba608e8a1b1fed18e650d8ff70e61187e5fc8ad4826b04d445345b7a80240ea1acc3591675100e2db8403173a377c42545b7909e18e472b459f80e201cc3d3450f81d2189479380e1238d131640c911c8897376c1f48e6e87fb068c5a141df86661c3c438883503be02621abc39d0b12214407190d9101e49b48be833886670264074877d22da026419981df874e0e740ef4333866602647d691010c3620d4419880f1036403c8fd80b106ae4d242cf8d93096a02021abc0992202186c074820325b221d424684a524ca16245cf82f107fa3db4300863d04570d5c11584a087fb499491c8b5716922d6c9478b510dd23d5c65585b71ac90cce07482030132440424684a524ca0ccc5a4928f16a244bc4e8433381d21df404c9101023a3eb430d8589201e47ec0a680b108964ba41ce833307fa431c9c484b50c9601040408cad0019112e04c80e90efa440408e8fad0c36080c93283d70186112c8fd90ff10364b645cf883d05e226dc5098d3b06d63872225cc0d10662e7c1b4839114260bc496c429596fe1aa20c1c7070722060a125cdc7151e2aa41bb8ac4840702640cb87f303bf3eb4880861b242d026604c83a7051d02660158819089621cc04c41d3933e01040c1c18303a6334204cc1df00561c1c40c80b701d2010404c83910436060c6688cb103a70a541014099a256026457989ed14d228b45928b17152e074c558409981322ab45558a8d02062acca028aa8813338ac89584c501322bcc4f68a69145a2c5c54b81d39ed62b2204cd12b03a61ee412580cd013239ec850424b942a29444ea8aa1152a2a7454c8ddb1ed219cc3a284b10aee092a04cc3e9019a337404c90a111e22cb47e38ae083a72b14a0181d2898b2a9c68c8aef26122ccc58193f915b1112e2aa80e924ca077c05b92370896187c262850f1545187e5798adf130a10946bd450f835e2a448a58a92898b03342e58af106ee42b2225caad1e324532147ce4d0055077e0cb802a81d3187c1128fbd0056206405b80e910ce2fdc418888f074a2f120e9ce0115b5065e40c90b481d3219c07480151f7a00ac40c884b032e1bfc34291eb187a143c2254197844a3ef40158819032e02dc7218bc4832f) (ReplayFast.packedGroup 6 0x219c418862f20f23e1c6d385af0246381a59ccb3b0f1a2ce26afc57f06da0bc48744d558b962c3a6a2c707077114be40d830b0a5e162440d8d2b1e9e127c0a7858d0c0e40b40068e811b4134b6433802c9a332b545698d5515a134561ef84da9a131bfc7554ceb8f521cca5d6cbad1a42180c303855700192eb60a68bac99a31e348494cab812a22947a98fe8988f165458885c5165d0cde7a4907e84030ce41008c470b560cdc25c8df086730ce4655833c98fb03440018c7c998b13dc2f14cad8f2a19047614cab902643946f848518d162142647d16f1519321e05b811c990307f412345db92f2176c7064c4d836e0032091c1231f7d30463078c4298134c1c5634c01963a2c7c58286f11a892f1e54d80cd16312ed62e58ab09757359c23942db8d2e0b6a571c871106928ce5198ae296e70bd40f64b71885a4c32519c83714662dcc51f4a3394662dc253dcd9f107d28ce51986970b8a29ea5cac74b1c3231ac8008c089237184c725416187da216c31d89c902c2246a5c3c70504361b7a5bfc7b118d21b7a505c04114151efe3fc898f0f7d1c5638a85e2949f21dc3d88a4f0f62003417187f896eb0bec8194b738b862dc6596874516512b8e587874516152a9e220844300192a2e97d8b2494f72a843a28a9c88f721dc773847b08f206f4174806494bb20342d34a2b90163a9a03cc89900f207a43544a2799021e8c830400f90d6003a510c70100b1287e1b782f120ed27de3d18c0093ab0bc41b783f11bf230c24e3c429007902563218094935f06fc43b8c4a934f0fa4843455b8e0e156c88f830d060601040c1411d823a1fcc92948dba32a16ba082c19f020923565258080915f124c2d348a78c8a313232ec0f10b75143e3848be6823b2b84453811d073a44ac55583a715220e8c56d8ae71586143c5758e2b0f221972287ca9115b6278452e8a21044a0044577411d95c2143c56e8875023a4942287c9670a1d229e659850e90d3430c9798ba510a31a24040450f90a22b0c570850f044a2bbc4f08a5d144221c4387896d0d2e20d456d8a91073a00445554851a132143e573929715de491c31788670a1e20344f785a7109e212c0ba829f1d0d143e923850f023a1e4e4338da68a1f219c1988fcd1b4d0cc6433862f101a4322187c70d0d71047608e8ae315ce1a5c5758791061e2bbc5158e2d062a1c344e18d3b1a110c3e41b869715de2bac56d89e114ba288494b879119664bf418a8ac3179a270c5708aab1a7e15fc2be411d95ce278452e8a2100560d5c555830f15b6047457786971f5a4a5c0618cb302562b0a08ed1e301d2143c312938d1e4e4aac5c78fdb023a1e4c7b6430f861e25b45778331252d0d5e1ab802a871706fc1c5847e904b05d45c747d78a920aac4524413882607e40a947bba0ea4ce445347b9885a37aa3d3c7970f3710ac42d477586f22ddc6178b8a8e9f236c10744a99e2a1a8c35081e709511d1e0c4818f255d1ba653b8fbb25fd1b162d490df01ad196e0a988168b6f0dac2db45ff82a6196a2fec36b19d513e60a984f88bf319e43cd452d990e37ba183c3070a5916361858baa861f331407441538b160c3a06ec30d02a5020606e80808287050c040413d827a02020a4c1490101034e069808081af035c04040d581aa02020a7c14f010102d605a8080861f163404040b1816202020a9c30f010102ee05d8080813b02740404015802a054a009c01302a5041600981048217004c08545f5952e2a6c8438aa68b4742c457b45918eca3de4199c0eb0eca1d7439d830903b64b2c386882f000e3aec88f87d706661e442c88b891362301442d84291a5a42da2c8caf715ea42c431f8d5a84b708cc64c41db84b61da47ff9377061203ac7ff87670eca1d7439d85911966076a12dc80d1c8a0e8c65992fd061203ac3b2875d0e76076e91f825b15662b2c5978af50852076a12dc25b0c7e17b455a425ba54e270461685a30b8a096c55745a3951a2e24549417190b23fb4961416782e2059c3704595800e2a8a2c8c8750c62163e0de8fa683b72e241f489b1094230140ed885a8a6b28145228a8116b6001c55e8aa315aa467457f91431641041e57b857915e502e605c810689f318c432d44c1943e291c04043478c7e2b2c2148af486672d445688afb163a48044ed915286132f3411dc39d1c89087e9008b1c83b71e444ed4179800e37ea075cfff007e03ac8f18450828b07cc9a740eb915e00fe3b491b91ffe1a1c01f8013002a16440a286032456196c326802b10321bfc2fa403f8ed246e4343803f0102163c881850b1d8a196c01588190dfe0c6c05f403f9ffe00fc0758179005603947d6417983f20c1c3438bc70dfe162491e403f8ed246e401f8fff0ece1a1c37181411f5a00ac40c86ff03b6205c2ff81790f66365c42f40eb8ed246e434380eb101a162401586ff043e181439285fc843f193432585f902f3003434e80be81d71da48dc8fff0c0e180c91588d50e4a18f4006823b02f200ac8f180eb1f5905e600b821f1abd03ae7ff816f01861da48dc922b007e1d9c3b2875d0e7603ac8808573252619b4758887502f22b0489b8aac8477206c5da417992ba370c715824b1386428469f9310807f00fc0bc80b6807f00fc326864b1ffe051c3b491b9001a0c24285823304d2483c3b2863d04762d7459985bf1f5a))) (q (ReplayFast.packedGroup 6 0x21d41b48966874b087c067845f11de30b41ef831715fe29dc41f8e410e9a1cec3058afd15f2437c3438eab06d21c347228cb30d72203412581f31a89087e067845f11de0f7c179887112da0e9457c8709106a0da45f2832303ca030c10f43a5819e319c22f896d15f623bc1ef82f30ce2253443883170d2e00241258af5064615fc0618fad15ed087e384850f101620340d98bd4830b01c409d41079a12502c6bf40cf820e15540674107819e00ac22f88ef185a0f7c1798af3020e32f457f870310e220d41b48323019a1fcc549410780561b0461683df07562be4769868518ce2bfc53b8e410e762bf4a0a8d08819f117c6168837019e168c6b740cf874630b4083818510ea0f7c262821f197a1f6461683df164217f45028a450c1e033a10fcc2d210e2c6a0c2c87511de30b40c283a51d7613143818b35197a2cea0c2c3df05e62f1c19183692041041e22f830f11de041c10f8b19166a2cdc57b8875030a2a6c68a876b1599061643a89f516323a7475d8acd0e1236c40c28b3a843f041c22f821f15e62c6c3868ebb2571087e61683df210d041e61683df106e041c4fe8b1d147a2cdc10f8ccf019f21043a287570eb20c3c48488ef07be0bcc74a84b30cea1a7c74d9367019e457a083c45f05e61214338894d020e17f44b68b3a8bfb15e44b68b2088bf242461682f31712109466f873b25fe4964127845f0bfa1a645198959118e1eac58e802b0ce23a2458c47ab884a24246168b890bfa1a6451987ab05e616246ca9259025e337c30589230c0d274e41985a906d238c2491c69913a51eae6168cdf17121cec484842525fe093c22f85fd0d3228cc30589231016203439987370f56277c2d34923a12e117a463c8190e061a343d489230e6a126624c88c709b1256647783df05e6164c66e895900561a346754959985a0f7c41b86970be917f622f87c1185a337c484842524b205745c485230e760bcc79e830f11de0f7c41b85fd17f62f9419188a103ca26043ad871314663ba44ac85930b2e00ac914821e92b330b45c4845f0f820bcc48484251e7a337c291830f24b2057447785fd17f622844c0875b25fe1c64028895914fb30b466f8909084a49640ae8b890a460bcc4a685dd0c3117f622f837706d61a5c5478cb31539117e6168cdf1212109492c815d1712148c97f82f31e7a0c3c47783df08be007c05088a1113a226446988e3116e22fc2fe8a7d171630846da837701a230442cb813b00e207444a64c21838e07b253ecb2119ba16522fecc2d1712337c2918909084a49640ae82f31e7a0c3c1ef88ef25fe117c00f889d116e228446988990142164c068837717ca071c0f681c90e9a29146658b2e88bf0c8c19383770042071c2ca88a1171637e2187c8ef185a0f7c179808f012217f45348e7b150a30845308b89084a3ac439d845f150224545c5913d180a29d453e8ea70d0e030c18783269d63308453085fd14d239ec5428091011e23bc1ef82f3084a117c48a8c050e1e3a9c061832306d22b8a753ca6d004e3eb45384c219cf62a144b68ea7018639ec5428bf914b22a042fe8a691cf62a144778c2d07be29dc41f8e410e761d343058a7d14ea1a1c6108eab97ca0c3e0f2830e98430db45288c2125f93a9e73d8a8500d601a40338047008601144778c2d07be0bcc191832706d207944b68a8117f229641b68a510fe63b2c2428a7514ee1c34722873b10161ae2744c5dd12993a1e38290d29d03030c19381e51afe1afc343900e9cf729942e18a6c8bfb30b46b7859311de183c5388e7b150a00ac2fe80cd0fe629422fec5930056023c1ef82f306460da47408a5114de077c383855b1d7629642fe8a609d03164c015881907be0bcc68a8cdd14b2298490581df0ab71a342ad4e7b8b7e29b20e4c69f039137ee6fd8cde9cdf184c6184e6d90de3a5a733c38f1cc1395e1ed8c3084e309c40064e4ba0de003271ec6fd00b13876382805887bb0f749b34e018d6e19843c14dfb8c1616ba17fc2ff115537e646981ec99af186c0a6864d19ad37be00b86950ab12e563a48b949bd70a6c0ba80649b8f11bc0a7860723ce2eb26e1d1f925c136a642c834710b536862468fe313b618fc6cfc485167d36667f189db0c7e3f7c59f49cf939e43c21a3c347216d365e7368b16995f32bc39b4d938466205a6bdc4b904b5162e2c585a90b4e03845c788488403038c1004d4581ae16a2695c81b1a560c2c523815304d6156462c8d449acf06dc8aa4d658336004a6aac305098209ac5cd86e08ab31ccc39b85590a1935164ca8bc4988f399c3de4bef8c1e2eae31f82be8dbb2eac3e942c7879a42fc47982c70db9194e329802a978b0f342238bbf888a0032500c42917de44f24c2c62f10ce0cc452e8bbf17892256317886714ba3e1c7c08537204508a6041811c835f311c1dc87f30f1a06bc1148d55130908a63c681af1aca2d5c53e8a0114820ee440c8d4518563bf441983690452225478c913f1376224c3e28429025636a459cc10f23b922566a283b910323032114cd4507722064419839d0c1635141dc88190f1a20cc1b48c2b1dfa06bc6b28b570f2a1e5c78c82291376224c7e18b390c2206a430992b722c610a43e241a9885a06a48ee42298f1a35945ab83e9077220646a28789171249dc39d8685112a08a435c4d659a8a0ee440c8d808247) (q (ReplayFast.packedGroup 6 0xf7c1798a491c3a2cf43858705168e2c4c5a781e903ce1b5c338894d1a163b3c74d88e1113a4d9c3098d0680b321dc2b7827f0572033c524853d010e0294010830f185a0f7c53b883f0e76148c1448059167a184c754813516aa1eb417587fc85731b9c29e80a50042033c1878c2d07be29dc41f85230512016415c85930716285454d83b58c260ff444e438b814a30b453b828907be20fc29186e700420c3c47782f306f639244118f2f13523cd44b984331d5210c41d293950e0a3b2a15cc0a5185a29dc14483df107e148c010830f11de20dc17985f506f617347248823145a2c647548f3480b31cec71e8059137a28ca13fc56f10ee30b41ef8a77107e1cec30587f70abe198a10bc1532181076600b841a818b06fc0628f8e822b0bac553847f036e00340208216818b15bc4c787ff136631e2052c8ef05e60f7c193801f1b6a1eac1878909185a29dc41f852302c6031434c80a5022a221c83588c5117207641bd894d0e320ebc1da81870142237409d41d9861e1eac61683df107e29dc29188ef05e60c9c00f80c50d32058c08a906b014a033c484827f15ae253421781d884ff0bcc06780a5061e1eac61683df107e29dc29188ef064e007c062869902c6045483584c50d821f646da836905722c0413f8d2f14150ae60678a49061e1eac61683df107e29dc29188ef05e60c9c00f80c50d32058c08a906b113202943ec8909084a4bfc92c922904aa02845a78d2f0e1621f440e868509063aca13fc10d067e30b41ef883f14ee148c47782f3064e007c0b1830f022a226c481837f1b69076638c92fe822b23bc17983df064e30b441f859b022906161b781d8822b23bc17983df064e24246168a7704fe0ed4050812f1e7a061c210874b014a031441f81630e761f640618db506d20454674836f06f62534068866f116622fc09d85d3030a076656289af1a9106160c28a9715e60bac0e8c8770715061638583ab03b21ae435b81f309720374060937500722a8454987ad10ee0ae208ac8ef05e60f7c1938909185a29dc13f83b501423cf441f81631b6a033c591842f084a045406888b512060dfa08ac7d9185a29dc39d80c5019e1d2c5aa868705e6242479e8425160210bc56b843111de0f7c193827f076a02840978187014a030c6da8369061e0434020845f0e1644ec0ec81f30d6e085c5a784b9129a19f433d80dd0bfa030429e80390019029647782f307be0c9c616883f02c6182c53b80c31b6a033c18789090b2e029408a827f1e7a0ed40c385dd0276230c45b80d106f63c9459e4115814a165c2ba81630c16148c061801f110e22e4068837b0b522c8a062c8ef05e60f7c1938c2d107e058c00f8db5018a165c0528185022a03420c2cc2d07be20fc53b8523061e242417988b3117222fc443827f1e7a0ed421985dd0275031647782f307be0c9c616883f02c629dc291801f1b6a033c187894d030a0dec0628a49168e40fc8cd418585e625346168a7714661c4c47783df064e20fc0b185230fb2007c6da87ab019e0c3c4848317030a2d1c51c906b263209fc79e913b076a2d04050867d0cf6221400288c51172238c0e888dda10e03420c2cc2d07be20fc0b18a770a46007c187890905e6247c25988871142231445c88e318fa4d9c30781848fb31eac59780cf0f563e320ecc811101a20540a981f303b2488a3d5c30f121223bc61683df05e629dc41f8e411ee2148c3d5859311ba184c3ec8db5064e007c44388a11172238c08a8c7c8fb323744848c2d07be39047b8883f14ee148c18786130042228447187d90bba234c17981c91299237649188dc91f71a1c6bf48dd875630b40678a770e761d341ef883f0c161eac2c988ef05e62cf45a38a211d023c923d5cc2d061e033c50b8a091646379c46e88bf22421eac1ef883f14ee242447782f312b223ec1934a178f56248e6168a770e9a3dc41ef8e41107e2424491895902ba464c3ec81c720d223824acc021185a29dc3a683df107e148c7b88e41061e2424179888711420e9446288d311c625340f687d90156071c9b54185985a44841ef883f14ee242417985970192253409d81870309248e61683df107e29dc2918f711c820c3c48488ef05e636d4193837b003e058c44388a1118a22e44718c7d11f7165c064894d030a0746218843303a237020c2d2ff24b206140e847ab985a0f7c067883f14ee148c7b88e41061e242447782f30ba6421c309913313da28b444388a1113a22e447183fd1b6a0c9c1bd8c7c87fb30b41ef883f0c2629dc291830f12120bcc1fe87aa918f3f5497f47d987be0bcc1d89193055e3f523d5c3a512991d1661683df107e182c47782f31dc11c0e58d860f166917f65248a091709155638590d2898b23ec5a74135819e2824524830f12124bfc92c8253026604d222fc70b05d60e2412643fd8bba3b3c0e39192874b0a248e481c8843f08c41fe41d9849e076462283ae819f23bc61683df05e6033c22f83230186087c4068fc0843f0e9443a8c39074a21d48f480cf11de0f7c179845f0646030c7d683a517f2087c4848c2d106e202c40688190b5216ac96c860b085e210497f873b1466093c657445f874a21d40678bf9043e242461683df106e0c5c1b488351062202c40c845f25b210bc1b692ff0b2a093c50b8a7724ee182c39d87370e6629748b68e7c88bf) (ReplayFast.packedGroup 6 0x19c4638896f18be28a42de8a2d057e38bc51a42bf806a00cc3738357147231c44ba893100620afa1abc2a1149228a43848a450dce00cc01880350f221b3c4ba89310b7a28b453c8a35057f15fc6c542a18b8628a2111ca37089a0b2c11140938f32414c2458a42812309ac1318149027e1404032408f810a021c5e288f2811b023c046875f10da21343d4875f0d1a1cc44368bb91825023e4368225168e1c2c642408d844a1d7c4368b13109a023c175808c811f15c4609408d808608941fd8aed0f82304c65c806b10da3a5c59185790ebe023455f82f30a2a0f5c5a786ed096219c43898a0914924a043c48e95115620244b78965121a27dc36486cb0d4a13240e281e91d363ce479d83b0811b102c426406b9676089459e406988523612023c047138230b40678c8700cf0a842d18b8b0e05011e6d480b70629011635d849117a5010e53280430b8a29b2021c7ab1512019c034804500d6010c02387451d9629b473d8a8514a20e9c0468a69005629c4307863f0d2e2a042428791012229d415f86e71c8a2f3475d841a811b023473d8a85011e024c4388a80811f023473d8a85074e20d42bd86e701222a02046ce7b150a0e9c3d58a8900ce01a4022806b0086011c3a28ecb011a20d42bd870d0e8d023673d8a8510ea1d1473d8a8514e20d5c52a858914da29840478a59223e21c43738a65011a2a02047c7ab15120fa4047836b08520efc7ae8a7a877f1eac54483e906d6389463191288127019c034804500d6010c02387451d9602443788a64812329b40338069008a01ac02180470e8a3b2c0488093077d1eae73d8a85044a2a04536806700d201140358043008e1d147658a650de202323a3d28b090a2a023a2ce7b150a393473d8a850122023c1b4839d074e0e8c1c88a5514a2298452c842905e2118448c8d3f1aee29b2372c87708fa1ffc0db86e48e331dbc6098d008dcb15bc00646dd8c5a3f9a146c81105191a7e3058c428cbf050c03245f5901a430427cc0e1075913161af8e6706cd120e1498400886310c422fca7f03e2054a218c0e314fe07ec860408d80ce01a4022806b0086011c76584cf0122023404987911f361b744c68a71124a00ac88084a509d1106e53083e914a90ff62058f98876b1a3437291cd06c50e2e51a847314610c3e7ca82d4857337c4029427f836e197c3d6925a84f71a4c2858181262a46e20c3c1870c2618444504187907e20ec1f687571141061635b86b9097607cc0fe84f900c904d64b289b10d4620f40f283d7248504560f981fd0bfd0296285823280df1dfc3b9937680db12942d74059985a0164890813480b301b461683df019e016441f8a770e7602943d5890911de0bcc1d5813502ba3d0c30983b123260de457b81c715fe2bcc5128e1d15ea01bc08a92f4826b30b402c8a7707be20fc29180a505120084187890905e6221c1d288c5129a06142198425144a09fc09a80031be5061661683df107e029448492ff24b2071c2ee813480db30b4067805914ee0f7c41f8523014a0a2401087ab061e24241798a491602109497f9259038e05744508887113226044ab806d129a3b5453e406d85121a7c38c875a80b301b402c80a5121230b41ef883f030a061c97f81c7185a29dc1ef883f0a4602941448021061e22740678a4905e60e941fe81351299061e0528021185a29dc1ef883f0a460a24187805900da061444389051172043422988ef05e610bc1d2837f064625342cb8ec0830b033c3d58b59121223bc1ef883705e60c5c1d5815702ba3d0c1d8836910ee06fc2108bc880db0164229890911de30b41ef82f3107e1f64036815d1e860ec421082eb03a2061209ac0a5185a29dc14483df107e148c18780211142238c44e88d1110e231448482f303da33fc9b380ab027601c40c388c680db02940108c2d14ee0f7c41f852305120c3c44388c511321f6402c890905e621dc0df83a5129a312c21092ff24b2071c05585dd1e5e04ec0368ed4822b3a047d6406f851200844848c2d19fe1a7c9b3894d11c6160c2c0800480b31eac067805916b22914551827f0b9a30b453b83df107e148c052828900420c3c47782f306f639247974059819e04d4552806f00b2045456b836d04f5045643b8389022909ee09a80cf154a23bc1ef82f3064603347fd8e49149201bc02c80a500420c3c4848c2d15ae37d421792ff038e09ec15c88410716227479788d1110617740f6867512990e2e61683df05e60c3c06780a500b201bc09a88ef154a39247fd8323019a2c8c4848ad71bea10bc97f81c704f60ae4420860b01860bac0f28317075614543088b3d0716230c470813b02fa01c43a39071001a3f5469f89c3052e2d3c10c8bfc87171624524802111a2220c0f684830d323b4215cc2eb149221dc0f2873b21a601041238df702fa0ae43ab8749168e3c445aa42b98042221c44e83a5118a220c4a68585027504d6037805911de30b41ef883f05723d0c09a42b990ee0da408a8d48826b0bcc18780a5004230b41ef883f14ee148c1d2894d0aea0a2447783230b2e3cbc13f8745145901be09a80cf00de285413f8e1d153509fe0528c2d14ee0a241ef883f0a46008418783b480df02946168a7705120f7c41f852300420c3c47782f306f61734724838b1e5e227403783fc826b1b9c0528021019e0c3c4848c2d18be)))) (q (q (ReplayFast.packedGroup 6 0x36ec7b3884a85b702f401f881b1032203c405870d1c22061439d8333035e4a646d440bd8746461c16d833124ca21d441a86e7007e20640b4938b138636bc0aa8d3b180a270491c8593101e061c92480bd169604d418c8b9e85b721d441a86e7007e0cc440c870d030e05a405e8b4d16822cdc3a682db0f124a4442c8d5b071627143058d870cc6158c7e442db903212342bf803f02d2202c30f8a5d0c16465448984eb139905a66cc848c817b206443a8331106a1c344e8848d017a1e4412640bd903221d419888350e1a274424684cf007e1b9c0c380d91036203c42c89c3138223c44a28d3b05b630b464d86cf0862001c0df80bd10063c2412085bb1ee2120407c834507ae05a47cf418796a23f746de9279111a31ca021c043030d17f602185fc874b010c1d24905808641aa017c02f0086271a481c043242123ce0218b9480f3010c03c48e3805e010c84048dd805e010c65544a9808600bc25447d7808600bc3eb47bb808600bc3dd45b7805e010c2db444b808600bc2254517805e010c28b403d808600bc01e412b805e010c09548cb805e010c7b44319808600bc18c4011808600bc00848c7805e010c46541eb808607aa461c0431d7122f60218bae9173010c90648b7805e322245ac02f00864db2454c02f1d4922060218880914b00bc0218d028d8f010c01786c68afb00bc021857c860300bc18043f380860fca450c02f00864eba44fc02f008627ca44ec043005e336244dc02f00863a6a44cc043005e376a444c02f207d221e01780431ea52216021802f18ed04c6021802f0261220e021802f139521fe01780431d0921f60178ece90f700bc84e4487805e121a065c02f0086032a420c04320011f660178f128f7b00bc78a47ab805e010c79d475f808600bc754474780863cba3a2c02f008622f2002c02f00091c96017887e8e0700bc44146e3805e21f2329c02f00862e0a31cc02f008622a22d1c043005e22922bdc02f008622222a4c02f0086227a03bc02f008601da24dc043110d113602188a080a3010c028441b808622721abc043113507de021889882d300bc43d403f903200ac40d880f101a202c1ab8fad220200fc8fd900f029a05a4200829f053a0a4c1e681df14f2437c87f80b1240a078a0b4c819005644041ab803f23f63eb48b681df02d2203486f83ad03ee02c201fc819005644041ab880d1016113401f841b1eda358a20dc03f089a20641ab880d245600ac880841b101e14dc3c3829f09361ef439282cb27364aaa24dc44d1032106c01f802b2202202c30f403f903200ac405803e889b2064015880b089a00fe01f8a790309113640c802b0d2e1c3c571839d1db9102606789c0877f34f47d142db9a7617147d18a9c81b3206c40c80d915b2106c40d8acb159a18fc16d8f5f01b22b641128ad50f2220644ae89c31a76219c56384cf0de23e8c2de8d19159e330c56442db9036036456c82db00c2017c11290411a5a3adc3c042db9036036456c8d2d1036036456c82db0c1626b47af822515aa1e4456580e915a636a44e18d3b1aa10b6e40d80d915b2089456a8acb1ebe0b6c1df8acd0eda270c69d84091aa22b4a204c81b01b234b456c43bf844a2064406880b01d2126c5c78d6285b7206c06c8ad9044a2b547af881909d60b6c01580e90a0632fc03242db95962b34496863f12661db206cc81b01b20b6c56a43978346199a12fc7090efe0e5a06cc83710363d7c407880b0f82036412f8e111551097e1df881b1ebe20dc3e080d90f222064407880d062e102456683571f5a440453c90df0976113442d88590c7a180c87f80b10dc605a4715825f03ee3e84719444d903620dc7af87c101b20efc5658ac708122b3488084bb1f5a20641ab86f1099e203c406880b1386270469d80cf1a32047401f88fb1bd642e2204c3bf10362b2c7af88370f82036456386f1099e206440585d30c7e15fc3b685c5138627045478d3b1292033c2fa8d19023a018c3b4931504c613ac2ac85e30c16437a1dfc81b158e206c56585bd15910e2e2af864e86af186c01542bfa00a14ac6f7410586c604141af42a1a32a40f4768424d8b8a165209ece6515d9048639c8557183102a6021802f12120be45c68c75085e366c82690770a9222f403b80a9014e238c4a68df5076e09f4790403581b604f40bd402f945200bc52485c3146100be5148a31005e28f42e287f3142900be0178a30806707fc1ca82eb0e162e94126824500663ea49b793ef008204844af4033872a1c2c0ff82eb049a2e942048bd50d1247dc06a80408063288c1d6402f805e0efc01a8357146a15fc018863f0b7625144e1838b006a00cc1ab8a350afe00c431f85bb128e25cc62b8a41005e0afc36087890f2229141508a390dda28a2150c8710d0e0ccc5f587f70ade277c398402f86ae28d42bf82bf0d8200cc0178031006a0a84524863f0b76251c493897318e21b343678a390cde19e43c48a4106661adc2528791148a21c43fb856309d228a2205c6390ed90efe52486f314510d5e1ab82a114910d5e15f86c10056162430d83bf148a102c1ab441b90ce194a205c2bf0066436488f8ebb1432287467d8a24877f00ac7d680c30c3616241128ae310e229341b4882d103628741ab90d91d7628645128a53184644a21abca150b8a28a215fc6c1006600d437383571472) (q (ReplayFast.packedGroup 6 0x1e4468e885b217a0b0455a492d803624b49638b3a925b248457b8b3f17ee2cdc4918927153610a400d879110b634748a88ab4924f006ca084923959a2c2459385c51e6d248600d8e9315362c242e28b26921f18e446c820c921b1f5c0fb48ff98263a8a186c87118c90416186810491f7006c182826b0cb523ae1cf82009123224427b479380361e4a423c0e31bbe211c45848cb81d623ea458c39b23e1210e04085a88403038c100908502a50ea642183a9171d228e1d7824f0e6d22562d785ab1bbe243c0a9445f902a117a448c92b0ca5223640e815304420a32434c0e3073607fc19c484f901a13540a9477789761dda41ac7891011209600d850e8a870a6464044d5842a32c222bc70b070621a21a0c0dd102d09f655d8f91157908fe070817a81271a5439b40018dde08fc33c8791012609f4691800112f625e469d898b20b909f637789c3138a34ec6c3905c847f19e43c8935110b2270c4e08d3b12f21b242a18e0c81271bbc3c8809309aa348c000897d12f226e44c5883b200e1f32000c6ef047e115c0c7863911b215ec49786530f2238342248001136e34ec62a8ced10460d040e5820c800320f441d816504fa14642eb8357000213d226ac6ef1382271461689791b0e20ec70687cd0a3215a2049c4570dde08fc3c889351272024c2d188eb10b2389c21689c1185a25e416a883d04fa112222bc6ef047e19e43c8885b184e414c62d8a431382271428c8543185a25e46c3883d08921f3c3e6827d08ae138c73440938cf224842d1818f0c8e414c04984d4847f19e43c88825138a3e147ca82af047e2642412c7911b0e25cc3e782a719d9206e3c889a91342361c6028f950f9d20665578a7715b90cae0d7832a81ab1a2434580d4901320746d947ed81120e245538c928eef1dc435f4709953e171c59544db82ca1d1a25bcb5515760dbc569440d946620ea195c32b16a90ff62c484b904b647ea1a7c26b1fc9097e3a5874903ed08fe9ad898a81b316245d640bd8e0618e201fcab30afe2ad200dc8190036097c4df80292472089443a803f017a36c406c880f069e182c6ee840d109a1cec14e829927c60ff498082f11162228c44889731802136c9eb84b7047e03342ce44db90ea3e7225bcbdb27ae1bdc54a434f9032006c12f89bf005248e411281af10ea00fc05e8db101b2206c828918f135a320c1eb873b023a44ac927842f101245144b78c150c7a276c6cb8fe324623f3c88284db17b5097e12f801b007e02f406c834f1b2e2c94558846d023a033c9ab434f803621d440c834f0746259c4b6848c869f006c40c85bd0b822a5475d86970e1a274212fc80b101e384412f801b103225b417ec48d0b7a274212fc0bd00362064407880b1c2225b499f422986d6226469f857c805b1b8c0fb401b805a006c05e8776805b006c05e90d4803700fc05e8db101b2206c40c8697000e0d3c3c8801b162e2bd4583842910b6270c6d78229091a2ca44338ce30ce22cb4456802d20d908a606c801b15ea10a434b8007069e1e4401f885b138634fc4f880bd1b62203c405870d1c2238b4559857d2595006e34b8007069e1e4401f80bd1b620364407880b045227b45798b19160a10a423986f1099e270c8298de91a7e2c7c12f801b1c224b2c2be8ab084531a5c003834f0f2200fc05e8db101b2206c40c880f101616f45788b09085218fc23989c104521c347088e2d155e33f4965422993a22c2c33882fd181208a4557434f817a20649ee43318b4607da16dcaf515e216f4579425fa1ce16f471b40bd817a1a5c427825f017a0b6c3848ae306d221c4112803f01b2206c40c880f101a202c020818506661dfc31885a9022a05d40b7866d0fd615bc3f6863d0c9e091c72f8205023a38ac1a78d4111f2033c25b425f85b602f4406880b0472097a16dc0bd05b61c3c1ce8ae285b702f434b88191afa02f44b680bd05b6182c41a822501b2206419886711e1227e45a48af900222a72198c81b04960b6c8ca860b017a00fc06c8819101e0cc44128aad152618fc2bf82f121d222b42108e2b12a2353c8084331844a426c21482f10662439c85e4331885236b41984835844a03645998ab315320db44b68af508520e2c6d683e9021e29ea16dc0bd007e036440c880d0b52030c16d883512da2bd241ac0bd0d2e206440d80d9007e02f440685a901860b6c412857f1e92213c57d8aad15f2092c54982f10ce203dc41a8808909f25b405e483581b20bc44078c1511fe0c8c1a58d9b07ae10841e7811c904b02f401f896d15ed0b6e112838b05b63f7431f89f502562ad21c5c9f1166604ac55942db88520b6c42e8ef713862ad455c89450afe3af42dd433196a22d2459f8ac10ce215fc178901919dd0b6e07b8821111610a4112885d13860b6c095869715190b6e5a88b49167e2b04338857f17b902f601f80d910362064410880d017a0b6c198848d02d23a849538429138230b441a8b9f104a0bc477b836b0c16222c2d480c311960e2a41ac33110320b6c246880d106a436420885c513a120d605e83311032206c01f82db02d24a9c4e18d3f1d42123406c9195106a203c2184835882234143ef811c904b10a45cf82f119be0e2e5a88b49167e19c48734345901a46544b0806486630b6c40689ef10ce2254317884b109e20944c242db901a0b6c4f788670c5e) (ReplayFast.packedGroup 6 0x15fc4a28bff180a2474210842b0fde21641b0809d0f2a03c443f895d0b76122c39240078012089416980f507d2006c41b89d1091a001c96c839110661b9c17e82c102d205c418d876d04990c6e18582c10afe133c18b801b106e270c4e089451a7630b42dd883d0b8a03c439d85951a3e34ac3c88cb682e30474204817085fb186c8808fad0b1214bc90c4007862e0bf430d8edd0056001c24289f885fb10a441b848d10420b040b4857f1dee222c11442d381ea006c41b8a33171226c460290970547077c0b4938a81eb0fa4004801b104a4bf46598e4503b606bc16980f5169a280456841db8e1a076c343818481eb32cc00d92fd104a0fa407a8aa315aa48d415140f587d20024412801b25fa32cc72282d30cf206bc18b824b0e7e44f4500914b136e26e44d889bb13ba2a3c08e88f112fa301444991a70352026470688610f4e03d427984f10bbe175c329911105ea1c92169c7c5270e2a84151cbd92549026600d861b220216241fe90df1746053a015c429025608a406185750b5100260238af300562c7404c8008851f10a42db4099808e026402389ed085236c411440098012011c58e802b16322bcc1f489ed106e2c6c99f86710d2e2a5c84c8ac90d8e10a42ea8a8684e702547fa85a28013011c58e802b15e620dc1398699267e21c40048cdf1376224c4db8d3f008e27b4564857d1b5a264c214836b0d2e2ce463f4273808e2c6c66f89b1180a2c740158b190036143c590876d162d03ae2878b20813332cc564406985a63bea023c047003631840758099008e164c0348387051e2cbc5948b0704e61d3437b84b1058236c4878860f136e36bc49e8f0327be1672147c06901d6026441b85bd06fa2742139c06901d6164c2ad423d939e009a034c0eb008e164c678839f051e011c1cf8099106e01a4726848c8307027c1a540698582183c00d8047073e20cc04c863f1b86060c4e080270b7a01a45634183860a183c6168949210e3f841eb812f066a34846b0823d054505e65a1831b07a103ae1848046819b09a48ef40998036011c438888f19e1011e04c9099008d026604c8041008e03ac41b81790bed026602380eb106e3a74438837d05f9011e02388750a49011e00d9097196a011c07588370b2614d404c80cd016e019c4d883a7180a39340b492a6819b03ac0238cb5013220dc2c9811d019e0e9c4e08e4d1b9a00ac0b44099906e164c29a824b030600ac05b868d023a44ac71580cf11f22704066834901322e32066cacf151e1d3406690a08307060c16040998f1208148bf404781d602640238d8f0d2e164c0d78544808f03ac41b859304e614d40d7804684e71a5c04cc0eb0b26060c04c82c0844b006c84b40eb8e1a089407582c1003620b44198875074e060a112c70d223e33c2075c01b0b2600ac37f8be70b2602dc00d920b0986047407581af044a27046598314844b20dc61680cf1a25060e2f7818315322a4c547842919f9060e30780cd0306264c26f41838b822bd209dc023003e1672075c02b0d0a03aa083c13b1182194a075c0b701d6041a0bccf1b030503ce0c3801b10ce25b430680f302f2369c08e842510ce0894557899901d22c3c6608273161a19e463589c118ca3022139c8670036390a112c96d044a2ed4546422590ce006c1ce883082f3061c0bc801b0e1a36020bcc60d01e6061c4b68867003605e46d3896d04e6047411283e7035e03a416084ad24720bcc6bc92551386270445689790af217846688b1e895b006c3838d8087cf0f9c4bd896d133644b21f3c96d257105e60c3896d044a1654588879307cd03ce3068453030e25b443382250036020c69690411f5e3adc09181af0e760b044c08505049610a42a280f302f10f9e2e58b2081e70bc4214885b138623c49b189eb0852270c69f8cef05e2272444988f107ca27146c38daf180a27040798b1b152e2c145d98bd920e21bdc27884ed07ce220a079c2f11d9215e46e4894d0ce61a0454e8b0b01e612b40164545957632942a24981830e25ee433897580364a72306c18712ea219c292c01b23d112b630684ad0ace13b429249759e1625b64338967803631220a4c149079d257604a82b70ca50d3e109834e8ab700ac2ad8098830f2c54545923f12ba2d243f98b510ce201ac3878dbd0dce2c5459981871cf23e8a4afc7db1831257600d92fd247d2566286873492af1a2424986b692a3353441f474f91be194a002c0050e9d036657f837315a902962c48625238e051c80f80a501b1251e2b3888092732c3c7c88b1080db030c0364935902216a2498c38f26ea0d8a496c42521cd249e22688e88d4b0fa41948f9f01861a942528dfa92470de48248b2c9243006c7e648bda4b615bc2b88d67001917b600d8c6087471e543294183933e060a160c011166a006c07a8a9b18921fcc0358b370e1e2cec4338d9e83a71c1c1c88f1b03a503d60868011166a0b04438886710ea2cec59f8af70e9a121459b819706fa2ad456690b707d217b46d28bd901ea1e9c47142c180222cd400d89f5106220b458483a307220e74373870715ee2b3455a8b3705e22c9c6bb84cf117901ae00d93f4802301ac008887515ed0046659801b25fa01041608b3f00222ad40cb8d8280232a6c56689f500222c9a160c86700d7006c410892115ee248c19f8429124e2fdc59b892d00d6))) (q (ReplayFast.packedGroup 6 0x169c25a917483bb061c00d80db148e1a4c05a81530106029421080e900d6124c2fd8a230b56182c061803f89d60b040848ab3007e18fc4998026821313ac008899318ce0c4c57c8aff15ea1d342bf863f1225036e06d80f58036048a06dc0b50036054c6c9868d04b6020c060c0f5030d02d600d80c1016a11a42328830818302cc00d8a470d26141c1e287390b3a154c43a846a816b03a403580a50b4210fc05981530106006c119825b1b260f4c337868d04c61cbc39580b50182248408440b58582108406d80d700ca02d42a89195003621d493d40b5816a2e7c2088d5f091902d62b685608107006c1828a4701060fd41ad86e1016a2352041c0a50106006c21080e903ba20440a988fb0dc20f5c86383ff1aaa1e248e88f33032a216c4e08c2d049a0afc80285270cc9093663d818683bb006c1828a4701d23d3471488d50182067c0ee8f33049a0eec4f3424d9c121cd48d090c683bb1cbc70490c70a5614a42d640a581d2006c2c48cd71e9a077422780a505863824863850319c107762c480b31cee142431191b30c12470c131859d07a6204c9dd40a5803616247a680a5030e186c303850b04b6364c34680f5802208945cf40e981ea0934074861b0a5d03a612680f5061603a42608387071a0e4c353833703ba40448d987e683bb0934074830b01ea006c2c4881709820e341c983870d4e0cdc730836703ba053c24b85aa8d4f13041c3824d072603d466b8445001a1a9c7a48fac8d4f186c81644c181ea0934185801b0b12205c00d86a7220105c67d0817083a71fcc0e9439981ae049a126c24d01e50df634a84c0861b0c2c763424d86fa32cc07a8bf90022093441b830b156e0c344e88431153a1714246424d906e0e6434c837d044a2c44126848c87330e6434c80f517f220dc185801b0f8212143a6837d161a001c4ed86f7173e1f7c8ca86ff24723e2c60281348dff0c2c523830703e20d3a1cccbf912ea21c41be83988c57138c2dd439180222ac205dc0bb06cd0bb6728806481eb102484c80f5030e011c236801b0c560e4499f870705da447c02040f5803618ac0c3804708da061c0238af301ea0c2455840f58e1a1dac1c8911f10e203d402082ec8d2f007c010832881a3034419345df85e2439a276c11d15d900b627984ed005911662ef90f285a31e3c16841838d2a298a051c0a303050ece212887b08b223041ab8279076502a662782f90152000c3a2468190a21ac49b8465f8d123dea32bc2f70e05189621a91128c1b064423e45ff84d63162296c6e70a5917de70b8419033a05ac00945ef934230144d489730f22229c2678c9b070b1b3c33e890e84030e1410045e180c203842d7858b097d177e2c580d68bb70b8439d87f90cae1fea2eac3e90b6e0bc483145cb80c601848ca86650a4e0eb480281528b3b0b2c0d1855f0019165643b8e5b11fd15f6178904c812309a41318091001a13f48c1865e816710f40594345917a06f472c40938c5a018c40683450b4e14a4049440781c610c440a90c1080e22c22adc153187e0c1a2a2c1bf0dba3b9c60b45358ce2289c3dd450f8d46141618e883c85f70bac7c742c185822cf47c98b268563410c31c415b92a60bec1a4410792a6083a050c3d905e6246448b88f112120c8c1d7929f05620624050815b020d05fe1ec82f306f2270c4e089c911e224244498323075e4a7c22e83e508b6057c152817f01423142278c8e505ad137e33e870289830c44388440383e61c048a441938342064a183c153108502962018625014a08cc6e341a98de6354a0c0cdf10981032e3388c711fb2243a052c625014a21140c0406b860e1c1c0358a8f003603cc6338c2b1c9a065c56a8ac506d22aa426f8acf171626ec44981a901e60fa40358a8f15aa2b3c5c589b711e2469c4d88c051b5e1d344ee8ac70dee2b2c06587a703ce438432987250f7a129c35044df860e1c1c00d80f3008e2b246158197155201ac5478ac51c9a0da434281850e762e244dd8893035226c460289b711e20fa46338ad51596135442787a721c2194c46784df0c3646546d48769035d137e34c801b13a617fc2d482f504ee030c72a4307803603cc112883725b2482c11d8011155101ae00d806b155213c47e68ac480d7137c4758acf01c6259c035882b0dce1c3c726830715aa2b440a9867121b216ac3058847094a336c56c44f188a6259c035882b1c9a001a26fcac9008e102456c44ada1be16a42d380d701c212ec3458bd6881320dc07943fd86063b1a1f3c41b038a41a21d3c56f0ae221dc0f78ee7183e06540de8c691fa10e7e06185ae800f001c079433580ee23a206fcc3d01c2225206ac0df01aa2f5218dc3a119e90bf61c085710ade2a9c23d42d3941e37720edc2eb1f39004600381db002220dc6598ea083b70044003887115e23e9474f417184d6385c4ca8dee8023001c56282f100120c5c00d8837044a2bfc75092fd03b6092c57e873f02e200447d68099018642820b8cafd17262bfc57d81710c7e2bd20b8c73f27162fd46ad85db1381001e004831701ea001c5a089fd02e22b44112812b169a030c3a68fad13b608aa0b8c00701ea0b4c00482fd058205c408e9295019e27040138b2a82e3002407a82d305fa0b0400389fd16820fa400d883707560c2c523822507222d343a68b8b1b4212344db89b10942) (q (ReplayFast.packedGroup 6 0x7dc5d48c5680cf0bc44544013832e03b403380130fe603a41258707001201ac63381af010636a44e18d3f01321a140c28041109e3cfc1d68543040a066c1788ab3151a391c845409981d200240098c67035e020c6d489c112f230b41608067030e1fcc0358a33081a20f430583d7013219bc409893501863d2483f812107a6108412785df0e3e2aea04cc0e90012004c63381af010636a44e08c2d00ce061c519883d07ae1c1c00d8099102a054c163821504ca151a04cc0e90012004c63381af010636a44e08c2d00ce061c519883d07ae103430589c3128a34fc16087f304961c1c035801b0b52169c0618f49024215fc31f80a522f202642488a3b032a201a052c087010a265c2a384c7040a16ec0cd80f7208d0266383801b013202240bc4099846603a422783ce8107004c00480990405019e07a8013802600fe02380f2802703cc2368af300122c7c4f680b701d201ac0cb8ab1002619cc6d886c68027004c4128b1a802703a40358197156211b45798009163e06bc5008b208013004c079804708da004c079804715e6002401f80e900d6004c05b82c114de0da421480f30d821a6402389ed162e009c4e189c911e2224c2ea839d156100fe00483330d0e03cc023801308da25fc1c8400981e6011c6968013003611b401f933f001221c46e78ab0807f03a403580f3008e004c2368af3085227b405b8d2d00361a343838197156216dc102917f0f123fcc42d8b21138230b40334015891e1c0a009c083002a054c20c85891c2e05ac009819101b617dc00d81230cca199c43a803f218e14cc2939004807f106470b816b02e1005601f808300363d3405c80150466096c6c980b10d1a1cac1e680a5024646541fb8bb70181029600d8f4d017200540528d92802b02e4041801b148e1a4c1e580150e6e124c0848ff11e8d042605c801b148e0f2c34980150e6e124c18281b30b55005605c801b148e0f041e5803f0f12020c074873b02123fc429c8b8f00ca0a640a181671f5a21d4306801482cf061c3058fad1ab60d1c6134143810602e400d8a47079604247f88305171e00fc3c480e900d6030c3a885a5124244040bb41098b4e1cec00d8a47060a12e40848b8f1cb216a406187511f9a0c140c3801b1e9a00fc3c480e900d604840b78cd7093e48ac006863d0f6a050a084c0b90796020c08440b9803600fc041816d01721c9c1e8829f1ffa169c25a8ee48173006c041803f02da291c05c81dd0b5612d40b3806483bb006c041803f02da02e452383050367030c3a8801b148e0c1401f878901d201ac091827b1f9a05de090816f858218fc61b801b02460c14074806b02de06cc1b58176836705bc00d812301e60c14074806b225205de3f9822525fa2e7a0b7c01b1f9a03cc1828aad0fe6004205cc01b010600fc0b68a47060a0bbc349878901d201ac03081b302ea05dc070816f07a202e4134872d144612440ca800d034a18f411293310ae619b443a88590496270c69f819b040a2f2a0cdcd0d069a17c457a41958abe154c332416d8466352c6c94167902608cc24993148213017c7f88400816b14e44b0403f807e02d41198813010639fc131815302121cc45be85012165042605a823302ce12440418e7f02a604242d34167807e1ca405a823310263ab47fc80f5044a187a0a1c22b173d04861c58af4816b006c0418e7f02a6291c32d8c99016a0f3c08483070b4e43b407a8995024221d48fe4121803611c423a8830821300fc1319194816b00fc13191950036020c73f865b148e02960588934807f020c73f801b007e02944098a5704650296523814f07a900fe0418e7f0036029401f8a4701620f5201fc03f010639fc0a98813046622bc39c403f814a030c160808301d201ac00d860b1fe2169405a806502420a7c5c783cd07a2061c40983051e921ce47e681091c8e00fa090ce7f19161ccc8638e072386204c34980b120fd029609080a5016b14e42958734814b020c0908ff11cfe054c05285a123860f3464582331cb202d2090c0831cfe054c00d85ad1af620a2052c0831cfe054c00d8065014a364c8cb80ef016b286c2d540a5810601945db88130d1a1a1c62080c0810703a400d8083078e0f240cd8a47014a054c0a780b10286326405a8f3302ce04845c786370fb62562090c0e9016a1f6c0904167905216b2090c0b501d2020c1e4801b078e291c0528153029e02c40a1819b1e66196c3468c99077a048439a91a100ca0a7419d80c0824314344ef852b0b5902d600d8083078e029432d868d0cde291c0a782c102a6326405883bd084203a403585a106b621cc5cf85df0919029600d8083078e291c1e48f4d0d2a16246b280610ab202942d080b3016a0d943d9833325bd02d600d8f4d014a16240418d65078e02cc0b681670d2a291c1e48bd10242153433240a581060f2400d8f4d0b120f1c5238695033603a4799895e8107006c05280b51e9a1a5413586e101b6020c6f790050306497462c852723a200340ca86648107029405a86e101b609ac34a808307f211a48e18467173614cc8e88668810702d43708b9d01063e840b38995014a036c1358695002e03a43ed850d183209241b2917481b709ac7fe82be816b006c091801b01b6291c1e28693016a054c21080e9030e077439c87370f123ccc39d8365010e06540d18c270c16) (ReplayFast.packedGroup 6 0x236a14bc877052e076c0794297821e171408a425b8a4e1cec12d82970a5621dc0ed870b05d6155402087bf0592091a295c4bb10ee1ad435882eb0aaa0d6c3df82cb1c710a5e25d86850dfa0a5c318835a852f293c0db88770cce0bac699425b8a4e048c39d852b09761c6408e8ee701ea470c2768059138221dc094838d077616a46f58ee901d60a5c31e8f411f6a15bc7a48c3b04b514ae25d8719023a3b9c07a91c309da01644e0812318ea14a631f810e8a4f1cec0cb8de108d500e601c8366819f0bac06784a28a4b1c2c28fc68b1b95026615780988a331a2425c86b68a271a143808e6a8a131c2c284450d871a4c5a285c89f18d514260ff8c9f0d021afa281c14f0581140627583f489ff197c0a744fb923a1c52047c085007e023a1e3c84d10960f1c60944c18e0604c225bc6ed022912a609e9146893b0e3424f849d0b4d127e1fa931f0581127676f8c3b1dc60f4a24cc6910d1e035a24bc0f5024608ec887447581d6001c7d1811482f303d41b4825702f111be2378b2e88e3075410092d088df2cb439f8b3288d704a4090873d01d111a6094873f0241119e33c908d0f3911964d78d3488a315e48189086889f0e842408175024d10fe1798cc688231f3c28f87d286d70e341b5440d936a34f43b6430f83e60c4216cc30f05b1020e0c1808280031cfc00041d780be075a204c5d30c9d10062e9850c87ff174c28942c18c0e0b021fac60105810f4e30182c0829f053c16043cd8c460b021e5c627058105060a082c0828f051c160414d829a0b021e4c4ff05810f1e31482c0878b193416043c18c960b021dfc62105810ef630e82c08777186c16043b58a120b021d2c4fb05810e7628582c08727140c160439188de0b021c6c589058108a6214822887170dbc2be4387a11212a2062c87701890dd640e83b486e301842c740ff81ba03fa1b5c86b10c90d9647a80e886b71c2c6c4412581ba24c2047c125011d07ae01081ea869f11048a7431186220d3a1a3c36b22510cee01083a4851b2034146433786162f120a2c68b02890a263808bbc817f1a3405f40d981b204820e4c28903910cce6f2810e86274f0c0944309a69a0452163d31901d10afe991810885473244075429d96ce048a14ccb6b021109ee5b780f484df1ec412b425b8c0a0b0212bc705043620745c391ef18da127440980fe849b2b0408e83791605092e37786ca8013002463a4007800e3ca2124c007096d08ee0038b62827b001c09e422b800e17f2112c0071ea1080e00386d483bf001c84f41dd800e2e820eac00708a1074e0038b968367001c7ac41af800e36aa0cdc0071731065e0038a3e8323001c9d54187800e35aa0c2c0070fe10546003815082f3001c5b64177800e43d20b8c007255d05be0038e1282db001c9854169800e33ca0b3c0071a5d052600388788287001c5044135800e2c02094c00716a9048e0038ad68243001c5ac411d800e2d7208ac0071625043e0038b308213001c59140f5800e2afa079c007154903b6003881e81d7001c5a740e9800e2d1a06dc00716bd033e12383a10081030624c86da817315fc88840b7800e0dd456b8371160102c60038b5d16aa2d1c0a88d0e814b001c5ae8b5517822d1a048c2330291020e39980910e6101ee102837c80d709a42228c06808f001c5048aed16aa04dc099802c80373fbc003c01b10ea001a00dc525000d004e02c8e90802304a4588400980b22702003c0f3008e00440038ab1032e03cc02388370036089411d933e800f03cc023801113da2bcc00380090fe62a5a004c0f300120474067891711f21c1c1ed8425021a0ddc22d845d059e004c03580411a49004e1bb8d9b021e04aa008c2250012006c009807b002232cc97e806b1c56092c0414011802601ec004801103a639343f9806b1c560da4041c0f30012130c41b811d15ea27c45598a990242033c452810f1ae101ee07988370036065c11d848c8027002400d807b0476004c004811d01e620dc00d807b0476065c75083db13a205a42e284110862038c40a83030b52182c7e9407b81e6002408e807b0022074c72687f300d638ac895836901061fcc76e81de80f703cc004811d003632cc97e806b1c5644ac125807b01070b0401389c3138234fc0678ba7151901ee0048fad0c36440408a88cb201d004e2c48fad0c364864880401181e620dc0088b9e80130024009801b01e6004443a91e880130024079804700f62ab4579830508620024785807b8bda462201fc1d504dd002601f84090012004c03d8699044a4cfa004c225010601ec34c80130012006c0d78123054612341df89d081331d3c12b408380f600240098b4b044a2d3439e8dbf0d32114c074806b003603cc09180110be62e7c6028305026a1b9c606407b81e603a403584290132270c4e089c911e230b44498083014a01ec05882f119be0dac5fd85d50c1600aa058c009146620948bb407b81d2020c0528009146623ac009807a814b0024519804700362c7c39f80ea81070024074806b0852026404189c31a76004c92480e900d610a404c89c1001230b45c489c31a76004c4128309246102660098009254a216c412924481072704616883d07d620ec0b28b8912f2270c69d80e900d610a404186e700363032041c01300120eac8a08ab915762acc4ec86790892290c5578519099e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c1268c52806b1cec07b803508d611a408e813d021218bc429803901d626fc09a832b025218bc090810f011204543788d53099e25cc9a389c5084a4e2c23984ed0c7a0c2c703840507ea0f4c1d283c9029a0f0c0a78145001902261c6808908e500e6342881d0d82059c380885f007102264e18d3b209e045201cc68516f21c0494986b6806b1cec0e8803500720224057813d0212043c07581150c7a04a40038e19138634ec6a986e70a3e146405d40af806a04a439d80f70342074401c80891b3a03ac00380ae832f1a2c74540af8e76043c08e8135022a133c05784ed0e16043c08e851f032e05440d8851912ae04245f783f48363043c0478bef017604220cbc70b0a3e402422b8cd30d1204241eb8bef011d02be3858d791386270469d805918ae03d4102900925e6328428f80ae825f0f2424993db00c902ee6a281d4811f053c1e940898e7608040cb403f8b8a03ca01cc1d10e7636740cb80390e76204464e873b0342074401a81291b3a047404480070aea04d401f81f302a60e44084860f021e104c1018bab0c7e11cc07a83d7138238244a48d4e807300d407b80070252068439d803910d604743a58749017600340d8870b023a205440688110d7200fc09784ed011e481c14d8361082d04be0978134836304d40c881b0817721ac08e8135017611140d8c12f09d902ee435811d01d619e409a8143022a04bc276810f099e02ec37381f90d9102ee4358815101a204435c81b1058a0b2405d83368363204435b8495036215c43fa84bd02a6099469c41b185c21fea05dc3d506be0cbc80b4039806a03dc00380eb03a20684094873b109604743a58749007206c408a8679026a050c08780bb03f325cc69d89c508e632ec1c68301021102ee40a880d1022326c37386b90d6e0aec0f98495017504be408812f1af106c621082bd0596216c3fc89c3022a1b9c69d83fe8073212c08e80071022003401c84210322216c276812f9382016464f80f480731c2c40a880d10221efc35c86b7092a089c0f98038806b108c0cb835503fa1cec07b8423032e1a1437e84c903f207446ba812f1fd6223403283410362345c01a412f8e76108c0cb80f70d0a13246ba808709824a4c08480f70846065c34286fd0992021c08e8d17025e0e42260c73b01ee108c0cb86851aea2de41a0c81d09220d0201ac51900690d562118355032d107e02c939e825f04bc08741f98846065c39d8ee90846065c07b84cd0e7603dc0d08423032e043c14d84c1021204740438085007e105c66681f9072204be307812e882f021c20b841f061606447774361865e0d82266c68509931ec479544c18dfa1a1440e8519111a0d02211c73b040304f46f0810883a30744317825a83a3074407b819704021ebc404420181ee06840cb800704010ffe6a9810e84030474100825a860326dc4e1850a8403182c09a83bb021e11cc4e08c2d19be075410080f4825f04a408481a1026a03dc097811c85ff0bfc18041d183a2096a104c209021104be2bb81430c7e34dc2768191082603d41ff83d707da097c21189c1129217940978d6088470adc46e43ff8c7e2eac1ff883e882718fc1f48cdf17560ffe27d89b083a3182c0d080f70e760eec3178197023a043c0e881d5040205445d541d18f12001c40e8d752526388a0d0c13d021206848ca82e901ee074409e8109034218bc0cb80f7232a0ba443b873b154e1c2c4c741a1834221dc7da81d487cf0ef41df806485a715140ea41a190ee03dc39d81a1032e0ec443b88551bba195432882d305d2157c553847c8763304c319884a846b16f408441a18e16068210fc8f703a9068607b873b10ee08d455381a1043e003417181d183a2075211ac56f0abe1fda10fc877046a15520d0c685149e207410f81a10017086c00543398ade0f043344297829a0f141e7881507a5096e084813d827a0452123c1bf105d085e21089ae841316f408a41c586da03ca07bc11501ee0566084813d8b7a043a07bc73b0a4e03dc0ac813d0d0a1bf477485191e0207e40408216827b056407b85270e760714284813c838b04a4075867902b21cec091852704b603dc6f0811d0e921d2c09a81150286142427683db08461c2c43481ff0a321ddc28f80f3008202dc0e2809d0412081412382e700ca055c087825f116e43a2104c4230cf2374447c88fd121225cc1d883af0e2e094c36884cd099213020e2c4230386082412a8081075e0ce448583691a7e37420acc1290e76149c12d80f71bc2047409a80f502a208ec09182f10e961a640a1873b08520a3c095844b03ca071477480eb1a22057c0f688d1118503de12d81350a4e048c094873b08d2048408e862f030a3e144e18d3f01ee104c53390d909da03cc682810e81ef149c39d825b08d204743178129024206147c289c311e2048c09a8d3f02e612ec4e48893138224244e2832b0e821d0c34c811501ea08ec5398cef01ee27bc061885301ea050c1eb8e0708ba05c4194815907cd03de094873b0c5e1d0c1c6815310a6070c08783d71c0e03dc31f845d08b642340b887cb118e011c265854a82e716bc2d380c31022104c35e885301ea08ec0b9425b8a4e096c23489bf0239096e293873b10ee096c14b806100c615c431683ad0cc614ec86f838d0aae0ffa14bc73b0a4e096c14b852b0e161afa295c29b1bd6) (q (ReplayFast.packedGroup 6 0x344308861301a625944d88989123e20f418e86a903a21e5c44084e50fa9034e31f857f180a25040138ded114e438c1a185a30b7607dc27083ef03d20a52068c63f0afe1c4c08e81211076356c888891313621e243cb87950cea13ac60289e31bda145444840b5837e02d43be40c598be30b428740b590de082c3c08533028902ae0a386e102f60e440698061873a0b0202fc1bf10de082c6ee886f028a0dc42998064808b02ac15f80611a6a08ec1b480450ee61dfc0dc846510ee46541cb805e808b0a74030836f016a092405582bf1a6a011411d83691bae06fc062877b0ef215cc0a240c5837e2b0479f800115721c04342884f075a0b9414f8d310cc211dc10a84b918d2067c1cc40b581560afc0308d35008a08ec1b4875d0ece3ffc3b481b901c215cc8ca805f0326049a055c0c500c3011434c829d04760da407a82f106da03cc03082eb0ede1dfc3b8875d023a06e4170824902ae03cc0a1873b135e02cc276805907be29dc28d86e9138212844db818904a20954129885b189e23c42d186530e3622cc46688ad03da1f6405580d080c308b408e8121053a03d41b680f3008a1cec11d8369037e018400682df0232270409f847708423e1405a8fff025104fe1b4823b0e7603d4116811d053a0db407981bf008a018400682df02322704090829f027e13b420e842f016904fe116873b023a3ff41b4823b01ea0a741b680f3037e0114030800d05be04644e0812107f2470c7ff8533027e092208ccc2d00b220f427683d7087a11da05ac85d10b618f43c4879101d61c045088219021e203436f863f1f560efc1fa4061853a03d41b680f3047606fc116811d02420bc4022873b02fa08dc03083d7107a26dc4d88d3f180a02d43b38fff238605ac276842f0dd221747cb8ed7189e18f431c81a511b203c44eb8350816b08b439d811d00c20f5c41e89b1180a0a7c7fe829d01ea0db4079823b037e048412487831a4614cc739406184760a7402280f506da03cc090822d023a08dc0df873b06d24acc08c8fff00ca092493185330a6e04fc4e08c2d02de0a5c878810900c202d209fce731a45046611d8369053a03d41b680f3037e0114090822d023a08dc23b873b1e7e04fc4e0810f02322e3423984ed077e0a5a09fc29d01ea0db4079823b037e30b402c883b09da182c09f8297047e43c415f411982ae05f40a187910f2e1e5407586530232270461680591ee220ec27683570c16184414b41198e021e240878687023210bc42b84ed027e1fbc1e78091101e28ec8f79293044e1aea08cc85d004e18f41df814107a605ec0d283910232100a11bc17d05e21cec21080b309da01641ef8a770a361ba44e084a1136e3e146278f9711e204a42a486531ffe231446f81571faa043c193863f1dd508b614e80f506da03cc022823b06d230f43bc840f10de18d47ce82df001a15cc288420b85ca0a7c7ce4045853a01141b792cd0611017e02f80e12182297c09340c58b920c22022c0c5053a08ec1b4812101ea0bc41b680f3037e011461e8fff023a0924195822d01d602d415f820b046e0194931856b0cc908de33c873b00c60b941708c272452290c305860f0aea140205ac0eb1ffe0cac61e811d037e048439d81150de202241d680b505ca08dc35982e12436169a044c089021d08de07581bf00c60b9469882e10602081431e8722845b03147ff832b049230f408e823b053a03d41b680f3037e0bc4090873b06d21c0411b806305ca34c41708205042a216c61389c31382182c69f8c2d06a239041f8822d109e1b12116c29d01ea050c15f8615045a043a11bcfff049230f408e80c504760a7407a836d01e606fc090806524c615ac29b8061057e082c33241f583ea0e42116c57705e203e41a1885b1386270477c8c2d16ea1b8c7b881f6841718f41e0860f1c750186380884f0b4d011611d829d01ea0db407981bf018a0484043873b06d2018402f820b137e1e0c08e810f21ba0b3c1208237045a045402280eb0f221bc481587cf07be26242768c0506fa1db415d40458d0e1ecc42f86df0bea011211ec63f0afe133c2054231804e043a105c29d01ea0db4079823b041621bc207831a84170da411d829d00c203d41b680f3037e0b8402f8157018a04840a1873b08a61e0c08e82310dce423c08a80eb0f22216c4e189c1138a34ec6168d871ee21f3c3e685671102082c36784cf021d08c61b4823b053a018407a836d01e606fc17081570286114c087823101d604543788791099e216c4e189c1138a34ec6168d870d9e3dc43e787cd0416251a118c10f0d0e017c14e80f506da03cc15e83c1046208f42fa8108857b1ecc087868700be0cbc4e08027077e0ed416482bc865f1ecc11d829d01ea0db407981bf185a016441d84ed0c1619942a6854f17a247d415d85f5047a0afa180c1bf01d60454378879110b642bc61340c5853a08ec1b482eb0e160c0407a836d018a03ca180c23b05d60da40628d3485c310842178477238613b2164c80d07e90b161da8730857b030426a89cd07220f9c1fa42bb87ce0e4414dc3b507820fd2132d1c3040612ec0a981f30d79080e1fb83f9075908061cf832683f321dc609840f07f6317466a85711f124754605859483a313947e441b18612170c199414590de377433640f7828e0b02057c10f06f62a6201cc11d16a2) (ReplayFast.packedGroup 6 0x22056c39d0d261cc2053c6911ad901e60fc89ae80e301648ac4003800608ec0a2804502f621bc1d8405183120e4c8c882c107ea06740934015876a02ca001c1b102420a7407a8045028a08ec001878906561e440758015058e047434681210e9a0054028811508a61ccc127810f01a60244276842f0dd1005634687010029014634686e703ba00563988015259e00742899194802b1a3435b40038362045409080030c16005437386f103ba03ac0a28045003a0afc0d8813c803b213c2d4851309f10056001860b028a08ec0df81b1023a045409080f500f200541f78f710eaa05aa00ac60b028a08ec0df81b1023a0a7407a82f1028601142298369003a270c4e089c51a7e01646c384ed002a04bc3e687d3006a1d4c16788810d0e06e40e28435054e183c1a8810901e2437c13285f520be11dc6c980d70bfe02ca00ac1b1023a03d400e89c100b213b44e28d8712f2270c69f860b028a08ec0df8045053a0da42b185650ace029c028860f0212437c3328233002a00d434381c504ca17d472f8d930812054c0ca8182802b18f40a1849b118a106c02c894905e2114c3e7888100e210d41538351021e03c42bf80f921ce417c09c80d70bd6070c00a40518362050c028892f023a0a7407a82f1008a051411d845306d206e43a38249006a3be44c884f511020a9439040a788a60fc430980ad014d00763058145047606fc0d8811d01ea011414e83691ce2216442d8b8d0c7a10dc276801d0ac6199200ec63d084204fc0a1810d08a604bc00e413f8c1606fc28a86150c22470c08492b30bea437c1c68ba3011d04be1f886131bfa02b60dc8034803b220442083570fa6225c329898d003a190449284e90b321d1a03cc003028a08ec0df81b1023a0454090829d01ea0bc40a18453058e1d3403c8dfd0f9a0c7c18e83ef07e226344c589891b0e36bc09f80c5180a3c0c60784af100619dc42c885b09b6106c2ec8343015a1c0a03cc11d0e9a182c08a81430ac615942b38079014e0fc41ab810b09ca0502085ce7110b2121c42d40a7907a37fc4d88c051ce2216c16c8437066901e608e8f71021626c2001c1b1023a0454090829d01ea0bc40a1823b08a6029c2b2856700060b1c0cd874d1076309c4db89b9086a10dc6d788f11b0e01dc2d187cf11d20b54026827707de0a0403c8327094a06cc06188da800706c408e8121025e000c3e485291ab5000e0d88121025e159c2b2811d053a03d41788143008a051411d8369034a216471d81df1386270409483ef07e234ec4a480030836014470d86d7125e21f466241a5836204840d2812e80071a6400141a5836214a2097c56503620a7407a811d256a13b40a2823b037e011422983690372092401a8d731c76309c4db89b90c7a10d421b8d3b1b0e25f403b935f11d2413c075870109ce264416782d505c203f413c83bd0722140439040a783620a7407a811d256a13b40a2823b037e0454090804506d2029c37386f103ba1bdc07586850006092401a8d731c76309c4dc863d0842361c3e882cf08ee0b8413283f901fa14a41de81f507ea04bc04740fd83e608541224003823a4ad427682f102861c4c0dc852910b2077c6ad89c313820fbc1f887531292126c02888c5000501ce0f9821506f9000e4978529021e15fc2f185e5115a123c27b868300e6000c09c40a7a56a13b40df8143021a114c35680350e9a03a40dc81c5014e03f44e089c5185a361c7bb883e81fb39c442c86430c820692053c6ad006a1d340748687256a13b439f87550ea60bc40a18453084202cc42d863b0a7a270c4e089c507e234fc69d89491b0e0d5c24d841b00a21f4c45d88c5125e2204153807106a2309413580fd0e621ecc07582070dae21f438184f7014e17a207ec4eb2306027409c80fd0bd216e42f341c585ca0fdc13193ca83731a1c0df81af016606e41fb92b2837306fc1f381b90726470c0558064837349c4802800d07220f141fa41af876a075c80282ba834b1ab43aa875300ee194c474835705aa0fc44a887d280eb01d43244091a0de1a340c18731076a0e741c980b3001a470c04841938f2e0e8a0c4c68d0f660b120bdc86f1f3a21541728ddc82df1cc4077839300c905ae6fe89b10ac6042e6028c350cc9017e35086a90cee0a1c0f540458476051402f8369008a0bac7c78ffd10ee082c4d781bf1fce1fac3368065034615bc3f4844f18d2091408591aa817302e40874145853a34d40e280f4827f317c09f4141938627046d7813f985a14143544127801a1a7405f40fb81f603e411540c78aca1e546b488a680bf08ec0d88453053a011416380f5021e031c02f823a818f077408a82f10242050c39d811d0efa05dc242868d01a6049c6028b91128237b44538e710b4618e432988e511b2031c18e81e703d220f410782d9136e26e46ff8d870faa04fc45685810b0608aa09fc8030f7a03e41a888570c55031e09088a70b462394329811d03ba04540a1873b018e0a5435483ef07e2317c16c83571316159c3ea40c78b46255408e81dd022a1cec25281b3035e12bc25380c7009a186409f40c78b46050c0fb83f1107a26dc6d788f10d460c9c33b81430b4608ac06381f6827f1cec08e883b136e23c413b83ef27d20802093c9651362247c41d883d063a1aa478184af09b504663cb82d481a7047417881210286))) (q (ReplayFast.packedGroup 6 0x45407481d5012603ac267840c812703a40ee838d02a6024c4e189450c7e20542ba8121022a08841c789a51e1a111c07885bb098e13841ba8f570251024e31f84730fde0caa023c1f5002203d409a802d0c5e011c27682f307b2109404981d521be27bc25685a701ba035c07086ab04261ad41d681e3049e09841d7822d1db208fa049c13509da10940fa80f507b20bcc087862f03aa27bc2d380e11eda127c01390e7138219bc1128909171e228a023c62f008e043c09081150c5e03a40ea89ef0b4e038407d84a501d61e4489784cf0e7600d42068853109206c47034011805a00440498811101a20540a981d501be0e3c10981f306c60d7c0f18101146e0b0c00640df83aa024c008802d00b7054c40a880d10220e3c10981f306be46ec6ac805b01be1acc1224093802200b431781d521be27bc25685a701ba035c07086b30d6a1aac10983ad03c60a44429404784ca0752008c1f503ba0754008838d056a011c4d08c050126009c2e18b648127024c15a838d0b8624e2008c1d50c5e07d44f785a701c212947b68011093e03e45c791c71bb21054148822681f303e44e1823e81f307746d78c5502d2011e41185c318dd004631781d50b4e3db425289ef005a07d483c80f901f600441d4858b049100461dc8047138636bc0b485c30021011e023847315ea2cbc4918b2881f7126498b40f98c5e07542d39079005a0c2c7b689ef03ea0514160863d078a0f04006844501f2381c42284b501ae087408d881d036207741dc938b1d86270c7bf8d3b06f248c207cc85309060cda054c241004e316c595406786f23dfa023c27d156500b60ea810d03ea000c3178047001e21ac853836b225638ac0338143026a048c08a80f5025213b408783d9004e18fc4e189c1138a272477b8d3f1212224c07c8d0d253e0ebc22e908d0266231c12a8251034e00b43cf84cb1f06152a033c047214e38ac0ea886b0c5e019c3b7884a80cf07d4853912b06d6003c3178067015216a42d7820b1b3902a685381f5225621ac00180c301c2317468083d71b8a2ec419186e711da1fe46028e8280cf040c4b140478152043c0fa80a901ea04d40ea81850c5e000c091804700ce13b41ec82f101f61a1c0b98815071a054c0138d431382081448483af03e6329a0b9c1f50c5e3d146ec87650d0e437c1ec82f1000627bc0ba80c301ae0984399878924960c5207dc0f509da0f6417881210286077407480fb0aea0e340a980271a8618fc87381c31386271477b8d910cea23c469f8d8701f2001482d905681f718bc4f785a701863db4191849f22ce23b2033c10f024604d40fa80030c5e019c7a2876504ca381c1c684bb004e30a40b940678c5e162c07a82f1028604342c980e90bc2471c5c783d71c0e06c4013863f21ce270c4e48ef70cea23c444980f900ce0c8c0af845c808f0bc40908143025200d41958f8519f2270c4e089c911e225e444983e501f608b42768ec907b249540e6908d008e04dc706800481f704840948f85138634fc1a58d3b065633e410289c1006a0454087867f209e03ac07d82650e020a3207dc1211f0a27146c389c31a7e36bc08a81dd01d2031c168815b01f5089e7b690ed0e6d02a631781d5044e02a41358e2b03ea44ac7a283d70d32000c13c838d056a009c4e189c111e234fc62a8909053a170c1a48af1155e2c4456e8321235a0ab213cc1f50c5e3d1489583d7000627bc25680c30dce2ec48b5426b8eca09940a981f3237502a60ee81f50006208c4d08b91180a268c11381d5021a18bc0498e2b1b9a216c31e8145004e190c56580a915c1024e31785e10b16471c5c78e070362024c31f87ef02a6035c4f740938c5e471c70382b508b209ac0498f4c83630e4c0d88249a00a035a113c1d50c5e09240fa800304f212b413286e7045a3634113427980060e3415a8227138634fc2e1829d15e22abc58881e1085229cc62d8bf1040a2c34373828c84cb169c25684bb0d6639d2124c1f50006077441189a1180a18bc113838d0b4e3db41fa863d13f5026604c8bce83eb07d40ea4241804e2cba116c38d093a16a2113c22d044e2bd211fc23f15fa2bd47c88afe847f08fc5968b2f220e2b8211fc63f004e3d6c9608f9115d508de86c81d4845b18fc4fd4227965a2b2c59784291f09082e24a8ff6820b084c08242018ab601920fcc303086207520fac45f201507ae0038fa301d507460df86dc83630e342d44011961a2c2c00891b482eb01946ef85a902ea214a0d2c123095213b20cac1dd104505ee2e18adc82d70b045dd83d0828b0e347b783f482830ed41fa413f877a0f9c77382e90ec609fc240413da7ca127c19e412fa45e205486c412792123b2430885870bba106c3818255076d01160a380ad1cc6053a001c1270362043c08a8003077616f415f4003836208ec0018369028a0bec0df8127135e07e408e80f5025e470c276805912de3e24022811510ee043c09e8e870aaa03ac1638fa3000e02b425f85bd0cce04241e285af2666035a09ec1b10476000c1b4814505f606fc09389af03f2047407a812f238613b402c89c1084221dc3c48e0f10c504be43b83bd23fe0ce405941278476000c0d8814506d2049c08e81bf00f20bea093c1b1024e13b411d814500060da408781150b7a06fc17d81090dba470a093c1b1021e0a7407a80d38c7e) (q (ReplayFast.packedGroup 6 0x652089c705020645ac261811322761ea4715816b0c7a0f141e084a10bb600320b5c3bb0289044e519883d136e26c44dd8c55180a224c41186f915ba2bc45b28b0f16d2146c6bc91dd189e1e8408988c6814345ec13a404f801e45ac011808d009e040c1c683bb03c61ec458a86f91046268c4d08c051722003c58186c1166606540b587b915b20d4c339838b1139013e0078b03141a2bbc97282f307b205fc6bc8f5b189e02841338b7108ba0aac3eb88e505ae013402783e51e620eca0b5c00f16062ccc0b581958e0a20747958b87014e1a3c7d5850282e710a42ea416b95b20d4c1788c8d264241620adc7a9031202b4837818302e6023a046cc95004602348b54091885e339c627815b05610236046824702060eec1c68593032a268c4d08059180a2e44575802515aa0bc48268a1f03ba003c616891f140a01645758217107620f426d851507ae317c360831904822d4c44e866f0122108496f8787052e385c0b58293022e053c1ce8738811b091c0818257077621dc0ea808d135e3ed454189b0842f1cec5198091812241bc08b83c504f1008e0118c9481ff170c58540238046208c0ee80ff0046208c37c824722d62c1c4f48af103aa15fc31f83e9042e44d42508add084210a414e838f1349085e519869b22761b1c14e40ff8046091c41186f903ba095c04689b1180a2c1c0ea8217004d023643b883d07ae076c0ea4023848e45ac4d18c5500b209840118a0515d62bfc44c8421246a26941c786d28047003c61680230df227a4578826f07d244ec8b0402391de30b462f81030b26008c18c80ff2276023457e40ff84de170c07f426f95e200bc5634261848e268c6168fb705d621dc12b883d07ae3e740ea42578e0a1cec51987a922c90956263865c84a720e48394251812a221c3cd88dc848f003c7be420f82c6059419441bd97021d345bb89a3185a20f40b289a1180a39c44d48d870dea32b430881bd06ae083c04a820c837b2e043088b77134230147388b911352361c4d1894918be1d3437a8287050643f468d87cf1006201433a9077041a18e449587bd11b213dc3ee8349069a215c74c40b58ade06f405a420f904626845c88c051346317c1ab83f311ae0be42178ce7209a056c107420b885e41dc105424581ae16ba120c1650d464aec1438746847f1e9c5b8820d8ca6064c2a08fc880af227c1ab8a2700ae235c33e820c83eb003c96541d387de07a47d9418b89664ce4616891f20ea01644a4863f1236009c0fb87bb10fe1b8c245818a83670fc46188163176101160a38e5900890696007926e83430e3c10d826f04ae446c6a340ff95ea00bc56540db831202b426c80dd19920e4476340b587f209fa046ca33171101fe43b82eb07120a0413740799522171c5704029848e19b200cc5bf15bd005e33b86a2801f0914007807f25a1003e007802910da043c03f8109002e170407981bf00f2076a00bc07f021200a400780e905d621b41c4808d01d6059c251801901fe09bc00b8443235611e2046c00f021e00a4046812903421e640d9407f805230cc0074029848a00a41288261001e06941c4833f01d202d4075867101b6043c120857f0c7e21bc03f84ed03a607d407a41d3825200d409080eb0f220bcc74a90ef047e45144b784d304aa094c219890f03a5069601480b501d6094409480e9021e098401481210f1619c4007886f03490986014810f04a200d40748121016a03ac094878b021206ce8988114816b00a413080f5001e21bc0d9838900fe13b4179810f03ba02d40ea41b3851a00a413080f502460bc408781dd016b094401a8225016a03a408481b326810a36014800f10de043c1288225065620bc0d2c2410c5e15fc31f8d2703490a060db844308fd09fe059847c84fb2c345638ed715b909e60a083d3029a0032135cae515be339456e42658f7a1a82014c245001e00a496881d5016b18bc007886f016a212a130c00f10de0062128c029001d093e2bc8e5c849318fc5834245937e003a120c00f10de18bc6938e6d071a0f1c4df8f87053e4034609849f0d5d08fe9e4871e845b1b5c26f894c8047008c00f802121ae2762113c6f10229088e57386f315b90886559914108e508766028b91012a082e826889c83c705341e283d283b313cc11541b1835a026a04bc461012e11720d3c80b0d260492030c81500c203720cfc3731ba105d62c6800c82e70f14006411ba38246f40cf8222801f003c081d2d104b502666918f850f1a14fc0c78098811f0e4404740fb8e02135207cc2f50cad037e179887d113623841ee841a800b4234002405b90fe1e7c38e404787260b04022c045029a1eb2016c213071e052c40581e280231c1410a86de801f0044007876f1bc1003e0fa8011001e429c1b580470c5e016c0a98d9d005a076202dc01103aa27bc0708c5d1a020f5c06190a703ea45ac033805b01ce2ca458386f91761016e00881d506d615fc0fa90a7001e45ac4f780e118ba34041eb80c30b862c3c5858add0ce610fa023c13501ea043c276822505e624b2016c62f1fae36e46f04011805a07d42c98011028604d407a810f008e204440a838d02a618fc02d84ed05e60f642128f5b138627044788909042605c41d78137049e078c0f281f301d2439c6da832711120ddc4598fb880b700b4049805b03a9024e1c6810f0242) (ReplayFast.packedGroup 6 0x1d7a06fc04301d2047407a810307760054276805912de270403e8671275a0f7c17987570eb21cec2c982eb022a3e8c26787890d9a02b492d8571097e037c1cf8f6281bf047407a84ed07be0bcc0a187471e86057447689071156464c0b885810b06072c219822a814f03d408e814309da05b41798f65136e26c40f388ad120e161406f40a1861620743738c6d04362e1c053868f098a0d9c09280a08587145c70c42c181d212dc075410791ce041c3e78e3505a9041e3cb8193020e10dc1a4426980fe048a05fc269017e0e746c9409d80fe048c04e8ce6857f016447c80710d86339a01ccdaf1a161a8c350841b03ce129c43e80f91159003e007803881a3003c06842bd801e11ba126c00f0499047e007811e8163003c05840a5801e029215dc00f25bd0ac60078e00855b003c6de42a9801e0d4a0efc00f03bd0a9e00790b0854b003c83f429f801e123214bc00f14b50a560078a6a8523003c4b8428d801e4a3a0bbc00f02ed0a1e00792ee8507003c932427f801e4b9213cc00f23fd09d6007878284cf003c5064149801e0522119c00f16ad08860078ad8823b003c08e4217801e2c0a0d6c00f1581066e0078b248317003c5ad416f801e2d4209cc00f0f0903360078b488137003c57740778776025c13c839d072609a403b4097871a0eec1fa404d81ae24d2023cc2d19be2e2429189a1135630144498cbb0f72445432985a3129e23243ad804d0136171c0d640438086325200ac38d008a011c00a82c0808f011c02291c316c20f3c131823300ca0e741e582c0808f0f343b080468087008c021805c80ef08cc4ff405d801e12342e189d08087091c01181030336010c37588231346317c651805c80d71eb4035405d8dd6208c4d08c0513461f042c98139071a0eec02e8aad00b20c6456d8afd03c601141e982c10c7a0f041ce885d001a08cc066405d8dd6208c4d08c05135225cc03e89a320ea19c462f8c2d04e226ac449807700ba10b402a8927012d01de3758671144e01f429a807707da23a41548c3082731bac41189a1180a26a44b98671144e01f44d1907518be30b4138894102322ab40c58af48087066c1238023042e008c55c8afb07d227f40818593185a016467f891f1712337c5738b4b0e761d5c3058043071a1d1c0f18045008e055c0b187ad07a605bc032812b0782204c8088bbf15a1010e0118ab915f61f040818be9185a247c4fe8b890eae246c24d88c50086261c20d835711de0fa482d8cff00b2252462f88230d4a26844d58c5503ce3014449803d10fa2dc4215894d1d960bdc07c864110463b0c4d0859f180a04e44ae84ef0bd5066e0cd86eb04420bac43b82470046040c41189a318be328c13a838d077645ac02c826704b909d637586711046268c62f8c2d04e2268460289a912e6289c4a08b9104c209d448d818b0f7605f43218a1f0f5a217421082eb10ee2b84565838900d60d1423f427584c22aac1208c8e84e31d6441e82870d4509863758823134230144d48973134609841f18e6e84c330b41f086eb0ce2289c83a87bb0ebe36da0cdc19b04c2268a133c1e3008a1eb41e982c10cb20f041c9827084c3091c0118ab9020601645738709048321dc0ed81d1238508861238a33004648e4081859304821bac6ab8823134626a44d08c5f185a25cc602894119462f7c95d883d050e136c3758a270442062c18c8b2c8483091c01181030b2627f455c8b4b033609044d1419b8046066a120cbe90631085e4d1819b97d2208a0c5c6710afe253417b818a8233208c4d08c0504e607dc1f68e6e813b0814067404f85e6306a011c023033602744fc81190206013c1dd8247071a008c8b585931046268c4d489a1185a01646c38c0517223dc457281e301821cec6ab8b89107a2be41f8802512062b3c4ce8c03042e1f5204ec00f009e0464346824700461f048b581030b261dd437a874d17022ddc4d189a91342317c6168d87180a2e440aa8f71107a09041f884db120614542908fc90faa1aa43c487970f2a0b3c16c81e513c623941ce83b50b4622240be8a1f013a00349be82cd098611047a54119848e013c01187c122d6040c2c9811913f23bfc0cd800f0f8249944118d571806268c28e8c2d1ee2136c93b4119801e1f0493287750dea2e045bb89a31352268462f8c2d00b2361c6028b9102aa3dc493b824109b60c64402851d15fa3f243ea8119042f1e5c3ca82d920ee0cd20ccc00f166506267d58a0281b7062455391170016018406d8199022d06560078b14809f013c64a410b82161f4a027c0230f820774123811322d6208c4d18c2d1ee2246c02c89a1172230144d48d8718be1dd43a6804f2112170c1ab88e705b21f3c0c98a1f15ea056e570802515950466574802515a5044e3a986111aad02360079272809f1bd441189a3185a3dc448d89a91b0e317c65687750e9a2e048448611089a0d5c47489370ad23f2408c87d480473254027800f16b645ac0468aff07d2040c011838d0776077441189a3185a016441e927715d61cec07bc1e301830624725404f811a008c027870502060e348b583bb0226078c3d8816b032a1a340ad8e5901ee0ed40608fab001a2dfc16e41959466063614e81d505e204347bf83e91712369450989b71362027c69f817f980a10a4646885b189e06342da874482d70e341dd81e30f62)))) (q (q (ReplayFast.packedGroup 6 0x26407a8115023a01644a180eb021e18fc2bf84cf0b7602fc0ea80f10c621dfc385852520be146406b40cf848e45ac067860b0132005412e82f307be35bc7b282a325a230c44d881e50de618c43738b0717aa15fc78240d19046355c61889a913420f8c4b98c050db223ca067c09922d6091c12e80590546268c4e08823017e030e7bf8f5b0de6092205fc1d510ee087c2b784091f6902865578aad0de610944118e57134626844d580550c2230b460288930142443205ac809024502c602c825c814f10641c840998132096c04c92d081430a2c6358904813b06940cd4099877600541c6809183aa01be03785250d8901f612f90fb03ed01ae0cd805915bd00f655d9387007a2bf202dc6f30329005600a80050dce010c07a811d0206016c0a8806b0286047407481350f8202442768123030a0bc40588899006a08944568da5094216e4087406b8086050c08e80e901ea016c09a87c102a20244276913b013a00d40878b890c7e26c42508c05084221643c480a080b7010c081805b02da13b202dc04300fe048c43b807d021d005602182c1000b010c07a80e9023a005409a8151000a04840bb81490e9a2e2c0e989b7137226c44dd8daf11e234fc6c38c05112608fc02d8123030a125c05191dd02be0e1a02dc103008603a407a8135023a0544090874d1f66079c5c589b1180a26ec44989b91b0e08fc0e9897d11be016c04c81290d1a13b4035810f0c160eec8ca8bab0c7e15fc48982630f1244e2035c043023a03d409a812101d21d340e981511f66079c5c589b1180a26ec44989b91b0e08fc46f805b09da25f404c812903ca0c442428167136e23c46d7814300d603cc8d3872504ca129c08a406b861620741c78125014e43ac00684d706e9016e3d384250dd23e1412c4005802a010c08e8151026a03d407481430206164c3e0809109da01ac360805b02460614178828f025622642258daf1a7e1c140f380a3016200d409482250d420c64363891709120012058c143023a04ac061828f040a1a343d48ff301de2034860405b8086040c00a8143023a03a407a813502a21f0404884ed00d6043c2c9913b006a04a41128b891f660c644db89b91362079c48b89c111e225f448e8b71034203cc8d3809d0c7e15fc0138473056e1e7c0ec805a813b05ac081406b8086005409a80f501d204740a180eb0ce2043c0358123030a0bc411488990b0234fc69d93ad117101ae02180150286047407480f5026a05443e08091013a043c075867109da040c022863f0afe02c403580b389da04743059195107e077c3b18263136e26c43c487a30f4a1cd44568c05123a13ac17b887f10b901ae0ea81030086050c08e80e901ea04d40a887c1012213b404e804501d619c408a804d0e7639645c481d302ae00e44db404d871e0c2c081804d088e04040da8a2b263a0a940ce80830fca1992026c7ad00d6060c006804d0e6202cc7b68eae809b1a4c02640b381de0bb2058c0430206050c08e80e901ea005409a81510f820244276809d014b043c022863f023a0544052860b232a18b40ef82e70ec6098c3c487fd0e6a1ccc2b78693080102960ea80a700d60034052856f20363962053c30b088e04040da931d0cce067415240a58f5a00340c1856f0cda1ff433187f7037608bc2ab81a71c7d01161c683bb0089027602180eb023a054409a80f501d2050c0818593006a04a400380b103a63ecc18c8bc3014a079c48b896f1382119c161404583c6011414d817481230bcc02c8425122e270442e8ef110b6112c5b887d7055607a4278407d808603d408182f10e0a0bac08e8059085e23e41a4834b174e081407880f3019e07447ce8deb20bd0056229804301ea03a408e81430206164c0878015006a04a40e983191316270403e81210656348c45387cf0c8e3e542d188e505b101f60818593008603d40a180e9023a04a418c89c111f201f431f84730f12001c04e809109d901f60818593008603d40a180e9023a04a418c896f11f200d4112838d077611d403e84ed03c61ec4048c877008603d4081824105d61c1403f8e8701e638540918139104e470c149842120aa1b9203ec0f5023a0bcc53b89b7136222b481c8268802b010c08780f5020600540bb807d0122047407481210e9a074c346848508a6050c012812305e20344308861306ae235c05389c3138a36bc69f8d87020d029e2398ded03250246346838d0776078c14d8117001a02cc16e80be80fb010c08e80e901ea0054090874d03a612140bb8713021e050c08184ed05e632f402c83df136e26c447c89c11f6636bc48388a71f2e079c03e812300c215fc01388ad0f561ef446f8f2c80c30e341dd829b00c101f683b809080c32a9c06d82bb222e002c8848060802b010c087807d002a18fc04e84ed0f5221dc17587051d0e1ffc05a8e58813b03d408e800904d1005602180f501d20474081801509da01641ef88f9014e3ecc0f287050139029e12b811c80fb010c08780e901ea1c4c07580a700fa05c427640158776005203ec11d03a619c40a182f300b20f7c53b896f13823ecc4db89b1275a01f40f38daf115a241c35085810b060454257870311c204c49b340a7808603a40758713021e04743ac875701be029c0b8c10302db09040ea40a78afe18fc33880f5023a050c27680a705e63ad430990e70f46) (q (ReplayFast.packedGroup 6 0xe41c386771e5903162198db6817f2cb40b4878d21ed02f60038fc4804707548b58001004606fc059806f017a02fc968800100460e840df8701000e213c10180c3003a182c8ca851325661cec2108d57184e1bec0f0401d8e02213c06186850039030e03986c5232a1da428940bf81861bec05589dd017d030e5638b0701a62b7205fc8230156221456140bd8002008c96880bb87421c0442783bb0d8a03ec07e82e50be902ce3808685000e2074012821b10120a245bc8d471d66217c2488117001a0ac413c87ec803b1b142d3801d042a07cc6ac84bb04e902ae17888230366268c4d08c2d11de30145c88f71004202aa057ca8f0b9e2b1a055ce71143e0132050c60f0af2208c65689a3134224ec6168c05172204ec0528e71143e194a03bc37b264a02ba02ec6850a19013665681130661000612382a322d60134001807706f601bc1b4805d264e000421d830b037e02ac2e18b0f1c061a1c058880d014102c60a5865a815706fc0008b2d25a20ad464c80a184064acc2fa405d800e017203bc077009a01bc3778003067e114c3c880b112de262c4e088590eda3fd43218ae10db22c1c2d188e50156138c05040ab850a0b643e94077809a000c03b806f0002121405580b30876170c2df846d071a0eec10190df161e476470b814e816702bc0428b2c8157001c07f829e80ef013403786ef00060cfc0008791015602ec32386450b6602cc4b789c10d9e1b2442d82b300ed02ee3c88859138202ce02c817a8157001c0578ae1165a06fc02c8b071382172442c8b170c7a0e341dd80970cca0a6c1c9857281431b3c3648077839e243a026c04d22d501d61ce8eac809b0a8c05083ab00861a6403780750099008600f8021195101d65bd89a3185a246c37781131ee2268460289a912e6252447780010f22316c3b68cad10b2063c4f8835703ee113420d8653117e24a4469881b040e0acc43e824b03da201433d8321064a13dc129404d80de02845bd89a3185a3dc44d08c051352361c47786ef08a61e4462d807505e218944ea8bfb009a1d4c7468d5712061f3203ac9a1180a1e4442c8001134630b437783ab08a601dc236896b014a16fc03a4077934230143c88859031e18f421089a912e60e3403b8b2d161e400c15985ee8133316c37787911d862dec4d18c2d1ee2268460289a91b0e23bc746912101560bc45fd80988157277403a80a59ee23a34890835680eb063c488895b00ea10e2050d16b00de0a8c5bd80b11345026637787911ce20132048cbe31045021e0f1829b001902161d081bf03721da47ff83e707f202aa03fc6471d9901be0038fb6809b0d5c440810a808b05bc00acc5b0315001e00a8003000e1b04022824d010e03d409a817906ee1e243d487b102ce03cc01a8d47088e452c2764045800e005403f8002800f0754043810f01ea0474042813502a2011408a8235009a001c1c683bb00dd0136385875d0d0e146429286b902a6035c0fe90c0808b021c07a810f01d6050c08e810301d2164c08a86ed008a04a40f5831912dd011604380eb021e005400180f5010a040c08a84cf01d21bb4338811d02a204d419f809109da0294022857f0c7e02cc6d1804d0e762e2406284a1136e25bc215842d17fe243c63840918ce2109417980590026439c4b7863d0c8e19141dd809701963db41ce81c30489021e8b5801500ce3814042c87705d6005400189af03b606fc553856f0cd619b47fe925a80d7093c5588b1715e627b456480bd05e218fc14786c7085223c464681cf1d7e28ba00ac015020501963428c6d16f20e3c6f189a4809f09fc0138198805701ac5584015802a00ac7f586fd0d0a213c1ad8631012100ae04c8015009e00ac08e80f501d6021409a8151000e1a1c3ae810f0c7e15fc03281090c1e2fbc4d3878913621cc448e91d280cb050c09a811d01ea043c2bf8229024618fc3ae80a103aa111c043830b0d0e04740a881b502024c7407082a5033a020c2e5878900ca077c0eb860b21be1002050c6870eba412c05f87ad001a46540c1873102a6141c05d400781d6050c08e8129006a001c33c8b89137226c44be8c05089217e438e80951c3231ac15784f30bae18e407c8976810b00ac0878085041100ae04c80150142091c8b592d1054607547bf83e9021a030c41186f3160e18fc06d802b00de0e3c06740db8c1618b43188bab06b61a1c3db40cf901a054c292814b0e76108425040c387d2268c4d089ab185a23bc60288931236337c5c48697012a44541398611119206c40fb40bf8d0e1eb4077402b93d22b1c21483e904de3154015828f1046182c361863a817b2bcc4f6802f15910286968808582da013e04c804f023a03d427680591382036c02784ed023a03d402c894301d602fc0428099002a21dc0db8115021e18fc2bf84cf0b7a16ec08481d501e21b74175844f01bd013e06780bf02fa026412e80a104ce06b40b7821704fe0bcc0ca86f31046268c4d088ef12121b5c6028ce9009e0a5c36c8ff5038e04dc05e40a184ba033c04c80150d321f0406189d901422ae2061c25d019e026402c89a31382208c06182a2819f45ac05f825d019e091a06fc77f0e160d6c34387be819f021c02c89a310460a8c0ea89af0de60afc5538ac6817f0264067811d01ea13b402c89c1017e036e09a8425046102fe08a8159002a) (ReplayFast.packedGroup 6 0x8c0ea401780720fa40008067104630c44d189a11356184c61688ef180a224c7b8869716e21e9c026400b80164b42007c00f0002019c0038823134630b401c80bd227a0fa46188b890e7623bc34b860b18aa010c00488990842005c2df82bd01ee01cc1c84017963e030407b814d014d003e00080671046268c02c93130055002e004800100ce010c342838d00161b9c4048b790aba4a4c3308030801700240008067008601742c9803907d2001c4118c311346315447780591c421a5c57587530eaa1cfc44c92c11d8e1d1c17781b28013001c0008009023a050c07a813502a2048407581770f22002c11d8123030a0bc4114812b051e2804038885b0c76112c2cb8205025213b45ec860b03ca0424079837d0039002e0048007024203ac1138009021e003c084800b000e04840758791000204d401289b91362361c60287a712d2216c45384550b4610447e587d2801f002407a8001026a002c1bb80f3000e0484075879102ee04740a4810f022a005c00786f11386270469d8c2d1aa6337c094860b061e0072005c009000e0484075800b0212089c004810f000e04840758791023a00040a8813501ea050c01289b7136223c469d8c0509a21e9c4b488a70c7203e40c383230cfa0324381402580120474000813501d6001c0908069021e1e44242815101ea050c8918e8d014a106c01289c311e234ec26880f9030e19f445a40258f4e25a4453865280170024003812101d61e440bb80010292043c00b800f1382089c005400f800e2164239802c8017164c000813501ea04740038c2d11de2e2466f873b08d2182c343800b1236083c1c681af010e07940f1932f09fe1632005c11d000e0484000813501ea30b45c4875319be23bc034879102a2050c3a38357083615fc3b6894b138634ec26880f9064608b48d3809f047a1742004c001001e08ec0058025008a00240178af30b7e015a017c009008a003c000823b004a002c0218699007e27f458e8ad11c3e0bc4017812b0b9a23c469f80c902e633bc0bf8914807f0fa4000823b0f221bbc8d6806918b600fc7618c31134626a4214842b0c2a185c61688ef12e6277420d88411712234436481c91f3d015e000823b000e2bec5628b9315e61bbc03880a1013101160048593001e000411d80250016011401f89fd15a200bc62a8090807f0fa4000823b0dde46b40348c5b1862268c4d489a1135610a46168973180a224c4ee803f0ea62e22004c00f000208ec012800b000e28140048c55008f35744114045801e000411d80250016001c0a48afb15fe2b145c986ef1d8602ac016c63d0776489404b400f801e07d40078001005a019c3f0402d801e0cfc00380bd005a208c7478298805b011405e9267134630b47b889ab1126268460289a912e623bc62a86ef008e0fa466f8b890d2e148c01f9123005a2282023c00105b50116003800113b209ec55c8aad157a2ac4411806918b610ac4d189a9134230b44b98c051d1a448c02b402d944e0cec7cf400f800e0004016824d02de062c156804316f6316c00789a904fe18f44b9830b033218fc1c683bb050e0fd41e986870b220a6c043839d028e020c85d808f0522311a016c02d22d500fe1f48b710f4e1e443778046805b000403380430d32164c19f80071aba208c4d189a9134226ac62a8c2d11de25cc602889300720fa466f8b8916e21a5c305852311321084215802d007e3dc40228047165643843298ecb119e06cc5b98e52808f04643a381b3100a0bd41258a27121d01163c8819308c62a7c0d58356807f268c4d48973169a2cbc0238b110f3206a2016c001000e0e3c86f801d01ba084c0f9802d06ba052c045880d24be090a01cc0011efd0096000800705520112005c001000e2ae46c78c5b157900260008007246a226457f400183aa00040058009000606fc059400183aa0434000811d000e0484074874d021e002c0048003067e03d4229802506fe13b408a81dd1202016406389c11f2e01fc2d14023a32a00760a986c48013002401180050016001c0008121023a043c08a803f08e62704616801b01e616f4084801d0072182c6b98128807f045408780070656075411a80398e02213c061400980460014005800101ea047427680591382043c31f847300121e2405a40238002043c0058005041202ec0ea4005800e0774002400b8002096c000810f002e001c0bb812101ea045401f80eb0de2043c3c88023024603b4178800b025219e40448eed07762e8c362400b899e1bc43c8808500161db411e9195138603c486f8d3b20be035c36781f300f5008e3788791023a10ec01181290112413c1018d3b21222634694402388760c2c1d08687001617d40584017800e0484075879101ea0474276805900e204544b789c10de2133c64d807f1f2e229c1c2400b8ed20712000c24722d6008c00180070002009403b81bf0166040c7db8017007201842bf863f0b8600945858add0e9a01641ef84a1128627042108859222e002c3c482551ee500e62e1800705062c2c56e8819161e016417989b10ce6270445585b11a45005e0038001004a3edc0ee8103067e27c40ad80e7160e2ca402c83df0e9a32f44c589c1136e26c47cb8daf11e2241c05f871300c2031410688df00da00e4099936703ce005a036c27703d24654193806d0d5100e646f8daf07be))) (q (q (ReplayFast.packedGroup 6 0x744d88915210e443462189ed15922c7c97b828b0c260be44e08127245100b60008adb158a2bcc17c85792452325c57e4025800200340118e2b0042001401280290056004c41186e7003a26c48868c430e76182c28c8197060d00ae64b8000805300940118ac3005224fc1118bf08053000464b8004804b000400680231c56001464b90cf13863154783882280470014011926708ae0002011c021001a00140118025005200ac00988230dce00040ff92f301aa20ba015c001000a009456f81ff25e61c2c06a926080532b6c4f28afd054e3c1c06840258002115c0024013884a268c4d089ab002630b46028893221a310c7fa8c6b018a1b641458523256d008e00080050e261f0401086990a5a208c4d189a1185a30147fa8023012a44542bd898304ba002c886804900961d6a011c00d1efd008600b92d0803b30145c8831518d6433c361893f033e2b4a00bc001071a0eec11b400b884a002a006c01d02de003400b82ad03161bbc761863f0331007612e8017001a007402389a10012301421780a8801f2f844428fc4801b001412e8017003a03b4968800f1aba0ee441189a9134225cc602800d0fc62e3413e8ad103522b4a00fc001073a04f200ec005003311c40004017800200cc002400f80020eec1c6868714960a6c0c084dd00e900264ee888515a90016002800902de026c066821704fe1bac62d8823031626846028f5b1af2013c31e8789051a07d4000838d0776025c1ce839305423b443b188d51de60202004c00500122d0457c8ae513f24bd45f4800b98b6208c72b89a3134226ac0098c2d180a224c8868c6b0516148c4824009800a00244fe8ae715f64a545958be91046395c00789a31342004c6168c0507c2443401387570e8d002600286710dd6208c4d189a9134226ac62f8c2d12e630144498ca304e24ce4004931b04c2002c03f85351eea004c57940098002001437588231342301433889a912e64ce44d18c5f185a09c465189ab11260024130838d001601fc29a83e31862182c86c80130b8e2a4a009c42500a9002e57a83db084a2dc447140098002001437588231342301433889a912e64ce44d18c5f185a09c4651907515c22b6c3dc81190a6a0e341f68c310c16436400b4005848e0004004800516822b945948acf085e316c5a285c7153a151496840058016499c002800b0dd6208c4d18c5f1946098492340058016499c00580090ce21bac41189a31352268462f8c2d121225cc6028ca304e2289c923800d00fe1eec1f18f75107e0014564400b8546000400586eb1046268c62f8ca304c2047c00e8ae0801700041c683bb21b21c24000838d0776436400486710dd6208c4d189a91342317c616890912e630146518271144e002c006807f0f760f8c41f815d1bea02ba006c0131595002e00090d900f1002664a8c910dd6208c4d18c5f19460064242800b1f8a00043758823134641d4130800914660e0443b82fd027e00a2005c0010dd6208c4d18c5f1946098483a89a1180a00245198485071a0eec86c801f0da60004519838d07760a6c1c0800b08f60b8c1c9800d078a025a00fc421154e217431e81408033047c5708019000200762a280178b8e2a42009c42f05f230145c88c75209a313c83b935e801f0f6c4118e57134626844d580550c2a30b4602889307c23d6c6bc8b71121a116a005c00105fa21dc1c082810e7628cc3d687fc80131bac41189a318be19c461682711342355c41e91b507c6136c25581f7025a0bfa003c00103f607c48ca8200800b05746fa4003862e000600380010012002c08e80f5026a0544090800506d2000c087800f134a10840c88017020603a4049874d171612844d8863f180a0eec42d829b0655003e00584ed001603d408e8059138200040028003001204d408786c102ce001c21280131af2040c013863d0f120cac0c48096800b001400b80050d32002c08780070242000409a80f50286047400486c102460614095889911e234fc2ea8427122e24546168c051712337c7b888a70f4e003a00bc00b00121a143808c6d0f12005c276806503a9005e000800b026a03d420f811c801f1d4c0b18330801745ac005809d000e002c0c5800100ce065437d88231342301400781990442001c0008217085232340a480270059003e0008067000e002c0c58043032a1bec41189a1180a0664003818b0012003c02e8473004e3e443c48421046639fc0a9830c801f000410b8009013620d46bc400b803a002c01c800100ce02f40078017122e27040e0842910b61f1c7784017801e007405e800b0072000403380430d3200243608c2d11de337c5c48f710ea61f0c00b860f00d5005e01081c108520d1c0b0859b0e8d003e00e80bd002e003a00ec00100ce010c004800b00721a1400f801d0dce1bec56389e905e210a422581e50d721cec0c6401d803a007c005803907d200040338009104630c400b89a318aa182c1c68c2d11de2e2489e80210e7603dc01e401d803e0004033800b003a1bec5638add031a1f0c038401f801600e41f4800100ce010c34c80090d82001c502923515aa2264178812b051e23c469f81cd145e33bc0518915022205fa00ec00b22560004715803907d2019c4118bb118aa007c44c400ba5a2000403380430012002c40e868500de005c37384d510122de42ae92930cc2) (ReplayFast.packedGroup 5 0x1ec40028539036e3f9a007c00110ee0bac38289af05f63b9c2b88e150a621ec40d18e4e801b000c00a80071c5600346ea8002801b000400580b70862117c43480e31be243648608be90b56182c45884a507ae2fb431d83131a1e4912005c21706e60882004c43125a1001e96881f9000100160008ee703de305c7c482cb1899000e0018195011a000e9688001000621a40ea4003800628cc00281dd0016208c6ab8165134626a44d08c5f185a361c60281550012374c00393990f1a348c2c9829522321f342eb890280134b44000800503ba000c5198d570c16002c1eb812f03a9001600292d0800f28cc62f8c2d107a374c00383db15e22be4579867319c9001e572867304d500160008015000628cc002800d0dce00247aa884f221a26dc0ea8d3f0472038c1cd8431000e430495482ef05ce38ac14e8349040a382a006c017002a000c51988231aae268c4d0861318be30b46028155107a374c006910d1efd003656d825107d601f2004cadd0df22b92001c005001a00440048fb70042000a006d2d10012004400087c10e26001489d8705109e38ac00689b11efe075412e869f21b1003600286c1180a2e44013801315c1002600a81dd1046268c6168c5f00220024007801e80130014006801503ba208c4d08b91180a004438980190007077441189a1180a000c0048885085e009c4f840038006001436089e115ca06f4561400d800200ec40e8303065a0d3c02987b300c613f439a8a0704da0d640064019800a1b0400e8aea802b4b441698000802700645654011800a00440ee8823134626846168c0500264b8430592d1071a00546e6863d0289007e885801e8043046c00040138002004c002803b25a1007e001883b107a05940ee8aeb15ba2b7c5728e8d0962017a009c01325a1007600c8ad48027000400280131dce0e34346839505720eec00f4011800a4b4400087a9071a004472c876301ca0f2c2d68ff7105212447878036802300043d4868d0e621ccc0568fab1be2004401b8081043233dc787401985f2082a00ac3fd0001004e1c6868d00c60f34028400d80020e0c082400b904630bc93b4005801a002c0b7827f002a0004005800d042e05bc00280190442325c146805b17e1002e0098021001627f45738b4d110a011a005c013004200340028699003a008c2128c5b140a3574005402393c22bac3778c5b022601a42158118803b2b6c4f28aff110a2dea009c7c10042003400280231c56004c5738afb15a20f6c17c801d163a183c8438451183a26c4483821d0e362fca00ec001161a173c4348a9e802700340118e2b00420014012802d00520f6c01580131046)) (q (ReplayFast.packedGroup 3 0x2e2003c007001a003c00490c1001616ac5f6801080270474001c0031c0900064348000802322c4000400f88620002006c45f0001002e6f8800080134364000400781c60002002c00107760e3486c40038002000c1828008800707540028003000e00346ea40058002000c003800d0016001406c886901c6117c21890d9218207746f885ab0c1622c41b28bed094a336c3398312801b4b4400083030861001e9688e05080e0002002c003000a001c0068e2b016e002c3828dd5000210c4071845f21b2203c6f890c10b56182c458849107ae084451d40058002001c006800306d21c141758877001e01041d387ff1002) (ReplayFast.packedGroup 1 0x6096c0018005022a006c00080f2800b07540018013001a0014003800f001200d411282ef0c16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458667 : (runProg 6 (evenMask 217) (s2458667,get4 s2458667 0) p2458667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h84 h100 h107 h112 h122 h125 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458667 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2911,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,Z3929,Z889,Z889⟩,Z1514,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4007,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,(R u57 Z2506 57)⟩,⟨⟨Z506,Z3581,Z506,Z506⟩,⟨(R u57 Z1235 57),Z4099,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z694 7),Z3816,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1402,(R u57 Z2078 57),Z2802⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3951,Z939,Z939⟩,Z1534,(R u112 Z2359 112)⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z4027,Z1105,Z1105⟩,(R u65 Z1685 65),(R Z2562 u58 58)⟩,⟨⟨Z564,Z3642,Z564,Z564⟩,⟨(R Z1291 u58 58),Z4119,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3858,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u84 Z1418 84),Z2150,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3183 u58 58) u61 61),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z996 84),Z3969,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1565,(R u63 Z2396 63)⟩,⟨⟨Z417,Z3443,Z417,Z417⟩,⟨(R u71 Z1148 71),Z4061,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u100 100),Z2594⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,⟨Z1327,Z4147,Z1327,Z1327⟩,(R u7 Z1968 7),Z2756⟩,⟨⟨Z786,Z3882,Z786,Z786⟩,Z1460,(R u44 Z2227 44),Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3989,Z1037,Z1037⟩,(R Z1612 u64 64),(R u112 Z2477 112)⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨(R u84 Z1196 84),(R Z4080 u107 107),(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u44 Z1801 44),Z2644⟩,⟨⟨(R u6 Z648 6),Z3763,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1371,Z2005,Z2782⟩,⟨⟨(R u65 Z837 65),Z3911,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2294,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3933,Z913,Z913⟩,Z1519,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨(R Z525 u107 107),Z3591,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u121 Z1252 121),(R Z4104 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,Z2684⟩,⟨⟨(R u7 Z701 7),Z3826,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u84 Z1406 84),(R u121 Z2096 121),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3087,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z979 84),(R Z3955 u100 100),(R u84 Z979 84),(R u84 Z979 84)⟩,(R u63 Z1541 63),Z2363⟩,⟨⟨(R u1 Z383 1),Z3385,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z4048,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,(R Z2567 u58 58)⟩,⟨⟨(R Z577 u108 108),Z3661,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1295 u58 58),(R Z4125 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),Z2736⟩,⟨⟨Z745,Z3862,Z745,Z745⟩,Z1424,(R (R Z2166 u108 108) u122 122),Z2833⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3204,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z1001 84),Z3973,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1582 u127 127),(R Z2404 u48 48)⟩,⟨⟨Z431,Z3469,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4066,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,(R Z2615 u59 59)⟩,⟨⟨Z618,Z3722,Z618,Z618⟩,⟨(R Z1344 u59 59),Z4151,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),Z2761⟩,⟨⟨(R u1 Z802 1),Z3886,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,(R u44 Z2237 44),Z2871⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3303,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z3993,Z1045,Z1045⟩,Z1617,(R u112 Z2485 112)⟩,⟨⟨Z469,Z3550,Z469,Z469⟩,⟨Z1204,Z4085,Z1204,Z1204⟩,Z1822,Z2648⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R Z2033 u48 48),Z2786⟩,⟨⟨Z863,(R Z3915 u100 100),Z863,Z863⟩,Z1494,(R Z2301 u61 61),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2942 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z925 84),Z3941,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1525,Z2337⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3337,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R u121 Z2529 121)⟩,⟨⟨(R u44 Z531 44),Z3608,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1260 121),(R Z4109 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),(R Z2694 u100 100)⟩,⟨⟨(R u71 Z714 71),Z3830,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u84 Z1410 84),(R u121 Z2109 121),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3101 u108 108) u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z986 84),(R Z3959 u107 107),(R u84 Z986 84),(R u84 Z986 84)⟩,(R u63 Z1549 63),(R u112 Z2368 112)⟩,⟨⟨(R u65 Z399 65),Z3407,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4052,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,Z2577⟩,⟨⟨Z583,Z3671,Z583,Z583⟩,⟨Z1307,(R Z4129 u107 107),Z1307,Z1307⟩,(R u70 Z1946 70),(R Z2747 u125 125)⟩,⟨⟨(R u112 Z769 112),Z3873,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1451 u61 61),(R u44 Z2171 44),Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3208 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,(R Z1586 u127 127),(R u112 Z2463 112)⟩,⟨⟨Z443,Z3491,Z443,Z443⟩,⟨Z1172,Z4071,Z1172,Z1172⟩,Z1760,(R Z2620 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4156,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1993 71),Z2766⟩,⟨⟨(R u1 Z811 1),Z3901,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),(R (R u44 Z2249 44) u48 48),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u112 Z3307 112),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),Z3997,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1625,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3566,Z474,Z474⟩,⟨(R u57 Z1220 57),(R Z4090 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2653⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1381,(R u112 Z2051 112),Z2791⟩,⟨⟨(R u84 Z873 84),(R Z3919 u107 107),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1500,Z2306,Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3027 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z931 84),Z3947,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1530,(R Z2351 u48 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4022 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨Z555,Z3616,Z555,Z555⟩,⟨Z1274,Z4114,Z1274,Z1274⟩,(R u6 Z1914 6),Z2707⟩,⟨⟨(R u71 Z723 71),Z3839,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,(R u44 Z2128 44),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z990 84),Z3965,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1555,Z2374⟩,⟨⟨(R u65 Z408 65),Z3417,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,(R Z2589 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3696,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1319 u122 122),Z4135,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1951 70),(R Z2752 u125 125)⟩,⟨⟨Z777,Z3877,Z777,Z777⟩,Z1455,Z2183,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z3985,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1601,(R u112 Z2470 112)⟩,⟨⟨Z453,Z3501,Z453,Z453⟩,⟨(R Z1189 u20 20),Z4075,(R Z1189 u20 20),(R Z1189 u20 20)⟩,(R (R Z1794 u100 100) u107 107),Z2639⟩,⟨⟨(R u6 Z635 6),Z3749,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1366,Z4162,Z1366,Z1366⟩,(R u71 Z2000 71),Z2771⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,Z2280,Z2887⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3312 u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1635,(R u57 Z2499 57)⟩,⟨⟨Z490,Z3574,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4095,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,Z2661⟩,⟨⟨(R u70 Z679 70),Z3803,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1388,(R u57 Z2070 57),Z2796⟩,⟨⟨Z880,Z3925,Z880,Z880⟩,Z1510,Z2313,Z2907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2926 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3930,Z896,Z896⟩,Z1516,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4008,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1640,Z2511⟩,⟨⟨Z512,Z3582,Z512,Z512⟩,⟨(R u121 Z1246 121),Z4100,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1886,Z2678⟩,⟨⟨(R u7 Z695 7),Z3817,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u84 Z1403 84),(R u57 Z2080 57),Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3952,Z942,Z942⟩,Z1535,Z2360⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z4028,Z1110,Z1110⟩,Z1687,(R Z2563 u58 58)⟩,⟨⟨Z565,Z3644,Z565,Z565⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1925 6),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3859,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u84 Z1419 84),Z2152,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3198,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z998 84),Z3970,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1566,(R u63 Z2398 63)⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4063,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,Z2601⟩,⟨⟨Z612,Z3718,Z612,Z612⟩,⟨Z1328,Z4148,Z1328,Z1328⟩,(R u7 Z1971 7),Z2757⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,Z1462,(R u44 Z2231 44),Z2860⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z3990,Z1039,Z1039⟩,(R Z1613 u64 64),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨Z1198,Z4081,Z1198,Z1198⟩,(R u44 Z1804 44),Z2645⟩,⟨⟨(R u6 Z651 6),Z3774,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1372,Z2011,Z2783⟩,⟨⟨Z840,Z3912,Z840,Z840⟩,Z1491,(R Z2297 u61 61),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2936 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3934,Z916,Z916⟩,Z1520,Z2329⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3331,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1653 1),(R u121 Z2523 121)⟩,⟨⟨(R Z526 u107 107),Z3593,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u121 Z1255 121),(R Z4106 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1895,(R u84 Z2686 84)⟩,⟨⟨(R u7 Z703 7),Z3827,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R u121 Z2098 121),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3096,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z981 84),(R Z3956 u100 100),(R u84 Z981 84),(R u84 Z981 84)⟩,(R u63 Z1543 63),Z2365⟩,⟨⟨(R u1 Z386 1),Z3386,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1120 7),Z4049,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,Z2570⟩,⟨⟨(R Z578 u108 108),Z3663,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1301,(R Z4126 u107 107),Z1301,Z1301⟩,(R u70 Z1940 70),Z2739⟩,⟨⟨Z751,Z3864,Z751,Z751⟩,Z1428,(R (R Z2167 u108 108) u122 122),Z2835⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3205 u122 122) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z1002 84),Z3974,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1583 u127 127),(R u112 Z2410 112)⟩,⟨⟨Z433,Z3472,Z433,Z433⟩,⟨(R u71 Z1156 71),(R Z4067 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1751,(R Z2616 u59 59)⟩,⟨⟨Z619,Z3726,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1979,Z2762⟩,⟨⟨(R u1 Z804 1),Z3896,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1471,(R u44 Z2238 44),Z2875⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u112 Z3304 112),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z3994,Z1048,Z1048⟩,Z1619,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z471,Z3551,Z471,Z471⟩,⟨(R u84 Z1207 84),Z4086,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1852,Z2649⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1376,(R u112 Z2039 112),Z2787⟩,⟨⟨(R Z866 u20 20),(R Z3916 u100 100),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1496,(R Z2302 u61 61),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2943 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z926 84),Z3942,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1526,Z2339⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3339,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4019,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R u121 Z2531 121)⟩,⟨⟨(R u44 Z540 44),Z3613,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1261 121),(R Z4110 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1904 u69 69),Z2700⟩,⟨⟨(R u71 Z717 71),Z3833,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,Z2117,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3102 u108 108) u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z987 84),(R Z3960 u107 107),(R u84 Z987 84),(R u84 Z987 84)⟩,(R u63 Z1550 63),(R u112 Z2369 112)⟩,⟨⟨(R u65 Z402 65),Z3412,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),(R Z4053 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1715,Z2579⟩,⟨⟨Z590,Z3684,Z590,Z590⟩,⟨Z1312,(R Z4130 u107 107),Z1312,Z1312⟩,(R u70 Z1947 70),(R Z2748 u125 125)⟩,⟨⟨Z771,Z3874,Z771,Z771⟩,(R Z1452 u61 61),(R u44 Z2175 44),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3209 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1587,(R u112 Z2464 112)⟩,⟨⟨Z448,Z3495,Z448,Z448⟩,⟨Z1178,Z4072,Z1178,Z1178⟩,Z1763,Z2625⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1353,Z4158,Z1353,Z1353⟩,(R u71 Z1994 71),Z2767⟩,⟨⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),Z2276,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3308,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z3998,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1626,(R u57 Z2493 57)⟩,⟨⟨Z477,Z3568,Z477,Z477⟩,⟨(R u57 Z1223 57),Z4091,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,Z2655⟩,⟨⟨(R u70 Z674 70),Z3789,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1382,(R Z2060 u100 100),Z2792⟩,⟨⟨(R u84 Z875 84),(R Z3920 u107 107),(R u84 Z875 84),(R u84 Z875 84)⟩,Z1502,Z2307,Z2904⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3029 121),Z35,Z35⟩,⟨(R u84 Z933 84),Z3948,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1531,(R u112 Z2356 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),Z2542⟩,⟨⟨Z556,Z3619,Z556,Z556⟩,⟨Z1277,Z4116,Z1277,Z1277⟩,(R u6 Z1918 6),Z2713⟩,⟨⟨(R u71 Z726 71),Z3840,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u84 Z1415 84),(R u44 Z2130 44),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z992 84),Z3966,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1561,Z2380⟩,⟨⟨(R u65 Z409 65),Z3424,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),Z4058,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,(R Z2591 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1320 u122 122),Z4136,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1952,Z2753⟩,⟨⟨(R u112 Z778 112),Z3879,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1456,(R Z2196 u59 59),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z3986,Z1032,Z1032⟩,(R Z1609 u64 64),(R u112 Z2471 112)⟩,⟨⟨Z454,Z3505,Z454,Z454⟩,⟨(R u84 Z1190 84),Z4077,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R (R Z1796 u100 100) u107 107),Z2641⟩,⟨⟨(R u6 Z638 6),Z3752,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1367,Z4163,Z1367,Z1367⟩,(R u71 Z2002 71),Z2776⟩,⟨⟨(R u65 Z832 65),Z3908,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1485,Z2281,Z2888⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1636,(R u57 Z2502 57)⟩,⟨⟨Z493,Z3575,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4096,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,Z2664⟩,⟨⟨Z682,Z3805,Z682,Z682⟩,Z1391,(R u57 Z2072 57),Z2797⟩,⟨⟨(R u84 Z882 84),Z3926,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1511,Z2315,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3931,Z898,Z898⟩,Z1517,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨(R Z522 u107 107),Z3585,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 Z1249 121),(R Z4102 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R u57 Z2081 57),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3083,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3953,Z950,Z950⟩,(R u63 Z1538 63),Z2361⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z4029,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,(R Z2565 u58 58)⟩,⟨⟨Z574,Z3654,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4121,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1926,Z2729⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,Z1420,Z2161,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3199,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z999 84),Z3971,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1571,(R u63 Z2399 63)⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4064,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u100 100),Z2607⟩,⟨⟨Z613,Z3719,Z613,Z613⟩,⟨Z1330,Z4149,Z1330,Z1330⟩,(R u7 Z1973 7),Z2758⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,(R u44 Z2232 44),Z2863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3301,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,(R Z3991 u100 100),Z1041,Z1041⟩,Z1614,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,⟨(R u84 Z1200 84),Z4083,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R u44 Z1810 44),Z2646⟩,⟨⟨(R u6 Z653 6),Z3775,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1373,Z2017,Z2784⟩,⟨⟨Z845,Z3913,Z845,Z845⟩,Z1492,(R Z2299 u61 61),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2937 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z919 u20 20),Z3935,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1522,Z2334⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3333,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4016,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),(R u121 Z2525 121)⟩,⟨⟨Z527,Z3596,Z527,Z527⟩,⟨(R u121 Z1257 121),(R Z4107 u100 100),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),(R u84 Z2688 84)⟩,⟨⟨(R u7 Z704 7),Z3828,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,(R u121 Z2100 121),(R u63 Z2808 63)⟩⟩,⟨⟨⟨Z88,(R (R Z3099 u108 108) u122 122),Z88,Z88⟩,⟨(R u84 Z983 84),Z3957,(R u84 Z983 84),(R u84 Z983 84)⟩,(R u63 Z1544 63),(R u112 Z2366 112)⟩,⟨⟨Z391,Z3388,Z391,Z391⟩,⟨(R u7 Z1122 7),Z4050,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1704,Z2571⟩,⟨⟨(R Z579 u108 108),Z3668,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1303,(R Z4127 u107 107),Z1303,Z1303⟩,(R u70 Z1941 70),Z2742⟩,⟨⟨(R Z761 u48 48),Z3866,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1439,(R Z2168 u122 122),Z2836⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3206 u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z1003 84),Z3975,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1584 u127 127),(R u112 Z2412 112)⟩,⟨⟨Z437,Z3488,Z437,Z437⟩,⟨Z1158,Z4068,Z1158,Z1158⟩,Z1752,(R Z2618 u59 59)⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,⟨(R Z1346 u59 59),Z4154,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1988 71),Z2764⟩,⟨⟨(R u1 Z806 1),Z3897,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1476 u125 125),(R u44 Z2239 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3305,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),(R Z3995 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1620,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z472,Z3563,Z472,Z472⟩,⟨Z1213,Z4087,Z1213,Z1213⟩,Z1860,Z2650⟩,⟨⟨(R u70 Z668 70),Z3784,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1378,Z2040,Z2788⟩,⟨⟨(R Z868 u20 20),Z3917,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1497,Z2303,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2944 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z928 84),Z3943,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1528,Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3341,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4020 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1675 65),(R u121 Z2532 121)⟩,⟨⟨(R u44 Z543 44),Z3614,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1263,(R Z4111 u100 100),Z1263,Z1263⟩,Z1905,Z2703⟩,⟨⟨(R u71 Z720 71),Z3835,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u84 Z1412 84),Z2122,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z988 84),Z3961,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u63 Z1552 63),(R u112 Z2371 112)⟩,⟨⟨(R u65 Z403 65),Z3413,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1129 7),Z4054,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,Z2583⟩,⟨⟨Z596,Z3689,Z596,Z596⟩,⟨(R Z1317 u122 122),Z4133,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u112 Z772 112),Z3875,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1453 u61 61),(R u44 Z2177 44),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3210 u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z3983,Z1022,Z1022⟩,Z1592,(R u112 Z2465 112)⟩,⟨⟨Z450,Z3498,Z450,Z450⟩,⟨(R Z1184 u20 20),Z4073,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1768,Z2627⟩,⟨⟨(R Z632 u69 69),Z3742,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1354,Z4159,Z1354,Z1354⟩,(R u71 Z1997 71),Z2768⟩,⟨⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),Z2277,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u112 Z3309 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),Z4001,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1629,(R u57 Z2496 57)⟩,⟨⟨Z480,Z3570,Z480,Z480⟩,⟨(R u57 Z1225 57),(R Z4092 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),Z2658⟩,⟨⟨(R u70 Z676 70),Z3791,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1385,Z2064,Z2793⟩,⟨⟨Z876,Z3921,Z876,Z876⟩,Z1508,Z2309,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3040 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3949,Z935,Z935⟩,Z1532,(R u112 Z2357 112)⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),Z2545⟩,⟨⟨Z558,Z3620,Z558,Z558⟩,⟨Z1280,Z4117,Z1280,Z1280⟩,(R u6 Z1920 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3841,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u84 Z1416 84),(R Z2142 u58 58),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z993 84),Z3967,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1562,Z2382⟩,⟨⟨(R u65 Z411 65),Z3425,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z4059,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u100 100),(R Z2592 u122 122)⟩,⟨⟨Z607,Z3710,Z607,Z607⟩,⟨(R Z1321 u122 122),Z4137,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,Z2754⟩,⟨⟨(R u112 Z781 112),Z3880,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1457,(R u44 Z2225 44),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z3987,Z1034,Z1034⟩,(R Z1610 u64 64),(R u112 Z2475 112)⟩,⟨⟨Z457,Z3517,Z457,Z457⟩,⟨Z1191,(R Z4078 u100 100),Z1191,Z1191⟩,(R (R Z1797 u100 100) u107 107),Z2642⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1369,Z4165,Z1369,Z1369⟩,(R u71 Z2003 71),Z2780⟩,⟨⟨(R u65 Z834 65),Z3909,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,Z2283,Z2889⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4005,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1637,(R u57 Z2503 57)⟩,⟨⟨Z496,Z3577,Z496,Z496⟩,⟨(R u57 Z1232 57),Z4097,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,Z2674⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,Z1394,(R u57 Z2074 57),Z2800⟩,⟨⟨(R u84 Z884 84),Z3927,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1512,Z2317,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2928 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z3932,Z911,Z911⟩,Z1518,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨(R Z524 u107 107),Z3589,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u121 Z1251 121),(R (R Z4103 u100 100) u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,(R u84 Z2682 84)⟩,⟨⟨(R u7 Z700 7),Z3824,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R u57 Z2083 57),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3085,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z978 84),Z3954,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1540,Z2362⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,(R Z2566 u58 58)⟩,⟨⟨(R Z576 u108 108),Z3656,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1294 u58 58),(R Z4123 u107 107),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),Z2730⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,(R u84 Z1421 84),(R (R Z2164 u108 108) u122 122),Z2829⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3200,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z1000 84),Z3972,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1572,(R u63 Z2401 63)⟩,⟨⟨Z427,Z3447,Z427,Z427⟩,⟨(R u71 Z1153 71),(R Z4065 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2610⟩,⟨⟨Z616,Z3721,Z616,Z616⟩,⟨Z1339,Z4150,Z1339,Z1339⟩,(R u7 Z1976 7),Z2760⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,(R u44 Z2233 44),Z2866⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u112 Z3302 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,(R Z3992 u100 100),Z1043,Z1043⟩,Z1616,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z468,Z3546,Z468,Z468⟩,⟨(R u84 Z1202 84),Z4084,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u44 Z1816 44),Z2647⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1374,Z2023,Z2785⟩,⟨⟨Z854,Z3914,Z854,Z854⟩,Z1493,(R Z2300 u61 61),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2938 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z921 u20 20),Z3936,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1523,Z2335⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3335,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4017,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),(R u121 Z2528 121)⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,⟨(R u121 Z1258 121),(R Z4108 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1901 u69 69),(R u84 Z2691 84)⟩,⟨⟨(R u7 Z706 7),Z3829,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u84 Z1409 84),(R u121 Z2107 121),Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3100 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z984 84),Z3958,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u63 Z1547 63),(R u112 Z2367 112)⟩,⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),(R Z4051 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,Z2573⟩,⟨⟨Z580,Z3670,Z580,Z580⟩,⟨Z1306,(R Z4128 u107 107),Z1306,Z1306⟩,(R u70 Z1944 70),Z2745⟩,⟨⟨Z768,Z3868,Z768,Z768⟩,(R Z1450 u61 61),(R (R Z2169 u108 108) u122 122),Z2838⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3207 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3976,Z1004,Z1004⟩,(R Z1585 u127 127),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z440,Z3489,Z440,Z440⟩,⟨Z1163,Z4070,Z1163,Z1163⟩,Z1754,(R Z2619 u59 59)⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,⟨(R Z1347 u59 59),Z4155,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),Z2765⟩,⟨⟨(R u1 Z808 1),Z3900,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1477 u125 125),(R u44 Z2243 44),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u112 Z3306 112),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1053 u69 69),(R Z3996 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,Z2488⟩,⟨⟨Z473,Z3564,Z473,Z473⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,Z1863,Z2652⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1379,(R u112 Z2045 112),Z2790⟩,⟨⟨(R u84 Z872 84),Z3918,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1499,Z2304,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z929 84),Z3944,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1529,Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3352,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),Z2537⟩,⟨⟨Z554,Z3615,Z554,Z554⟩,⟨Z1269,(R Z4113 u107 107),Z1269,Z1269⟩,(R u6 Z1912 6),Z2704⟩,⟨⟨(R u71 Z721 71),Z3837,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,Z2124,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z989 84),Z3962,(R u84 Z989 84),(R u84 Z989 84)⟩,(R u63 Z1553 63),Z2372⟩,⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4056,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,(R Z2588 u122 122)⟩,⟨⟨Z599,Z3690,Z599,Z599⟩,⟨(R Z1318 u122 122),Z4134,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1950 70),(R Z2751 u125 125)⟩,⟨⟨(R u112 Z775 112),Z3876,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1454 u61 61),Z2181,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u63 Z3231 63),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1598,(R u112 Z2469 112)⟩,⟨⟨Z451,Z3500,Z451,Z451⟩,⟨(R Z1186 u20 20),Z4074,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1784,Z2630⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,⟨Z1355,Z4160,Z1355,Z1355⟩,(R u71 Z1999 71),Z2770⟩,⟨⟨(R u65 Z828 65),Z3904,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,Z2278,Z2886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3310 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,Z1634,(R u57 Z2497 57)⟩,⟨⟨Z484,Z3572,Z484,Z484⟩,⟨(R u57 Z1226 57),Z4093,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),Z2659⟩,⟨⟨(R u70 Z677 70),Z3801,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1387,(R u57 Z2067 57),Z2794⟩,⟨⟨Z878,Z3922,Z878,Z878⟩,Z1509,Z2311,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3050 u107 107) u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3950,Z937,Z937⟩,Z1533,(R u112 Z2358 112)⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4026,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1684 65),Z2548⟩,⟨⟨Z559,Z3633,Z559,Z559⟩,⟨Z1281,Z4118,Z1281,Z1281⟩,(R u6 Z1921 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,Z2148,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z995 84),Z3968,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1563,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z412 65),Z3441,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z4060,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1742 u100 100),(R Z2593 u122 122)⟩,⟨⟨Z609,Z3713,Z609,Z609⟩,⟨Z1322,Z4138,Z1322,Z1322⟩,(R u7 Z1967 7),Z2755⟩,⟨⟨(R u112 Z784 112),Z3881,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1459,(R u44 Z2226 44),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3988,Z1035,Z1035⟩,(R Z1611 u64 64),(R u112 Z2476 112)⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨(R u84 Z1194 84),Z4079,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1800,Z2643⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1370,(R u71 Z2004 71),Z2781⟩,⟨⟨(R u65 Z835 65),Z3910,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,Z2287,Z2890⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4006,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1638,(R u57 Z2505 57)⟩,⟨⟨Z503,Z3579,Z503,Z503⟩,⟨(R u57 Z1234 57),Z4098,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,Z2675⟩,⟨⟨(R u7 Z688 7),Z3811,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1400 u20 20),(R u57 Z2076 57),Z2801⟩,⟨⟨(R u84 Z886 84),Z3928,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1513,Z2320,Z2910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458667 ok2458667)
