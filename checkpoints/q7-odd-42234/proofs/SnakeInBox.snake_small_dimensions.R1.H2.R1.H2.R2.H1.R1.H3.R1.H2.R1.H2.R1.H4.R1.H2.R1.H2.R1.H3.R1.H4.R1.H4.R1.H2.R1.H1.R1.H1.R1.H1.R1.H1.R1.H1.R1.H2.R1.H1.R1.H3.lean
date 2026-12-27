import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 31339772813337) (lf 123710025195727) (lf 3408201)) (node (lf 99516071190675) (lf 140200686117039) (lf 136904835915977) (lf 14630821978)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 13577312605488242360368) (lf 126455112319016)) (node (lf 837765199746654370) (lf 188022327394326) (lf 141304358772929) (lf 16644751446))) (node (node (lf 73735) (lf 136902151184553) (lf 123710025179345) (lf 3342685)) (node (lf 6715326495144419672198) (lf 7121298999747529801888) (lf 9150666052579047833768) (lf 1572871)) (node (lf 55528894341157) (lf 14027432133) (lf 9445818463007429755056) (lf 102266795671606)) (node (lf 3288719399) (lf 1794139) (lf 3187075) (lf 131956697071716))) (node (node (lf 1417373) (lf 68723570860085) (lf 13134568226422339960868) (lf 3424615)) (node (lf 120409073885339) (lf 125908377182403) (lf 16175177933) (lf 11275477032)) (node (lf 56627600613411) (lf 16040714439) (lf 16711884985) (lf 13423345736)) (node (lf 62125695672361) (lf 53332555767837) (lf 3326221) (lf 62125695672361))) (node (node (lf 270353) (lf 139101174472877) (lf 62129454243941) (lf 3359103)) (node (lf 12684861589) (lf 8486430125394151096454) (lf 69826572574823) (lf 16912449553)) (node (lf 101716705222793) (lf 1744981) (lf 140754468831452) (lf 16644636744)) (node (lf 1387141674337476628) (lf 139103322218701) (lf 3473717) (lf 1387141674337476628)))) (node (node (node (lf 1204359) (lf 101717107974313) (lf 122610245099679) (lf 3375445)) (node (lf 117110136283283) (lf 140200551866527) (lf 132506789388489) (lf 16107217008)) (node (lf 123705863938201) (lf 113813212455107) (lf 132507192107217) (lf 102266661453876)) (node (lf 7315234853) (lf 136903762043093) (lf 141304224686305) (lf 125358956118106))) (node (node (lf 1368199) (lf 9150449853405433594024) (lf 123709622460577) (lf 3440993)) (node (lf 18143619751945) (lf 9445602264933327044768) (lf 16040681643) (lf 14362402902)) (node (lf 99517413499043) (lf 15906480325) (lf 2039991) (lf 16644489270)) (node (lf 7449468967) (lf 122610245001371) (lf 3416479) (lf 131956831289446))) (node (node (lf 9961593105864873607174) (lf 106115557187765) (lf 129757943210180) (lf 3285391)) (node (lf 837756402579759250) (lf 125908377247941) (lf 15906676909) (lf 1572881)) (node (lf 56628540203047) (lf 62128917192783) (lf 1153058409375531192) (lf 15033958496)) (node (lf 132503030849705) (lf 123709890978005) (lf 3522835) (lf 132503030849705))) (node (node (lf 1319057) (lf 7084401006900703232156) (lf 62129454243881) (lf 3506559)) (node (lf 4228112407) (lf 1646665) (lf 69826438291503) (lf 102264782405656)) (node (lf 8560118005452542083208) (lf 1531274456545656852) (lf 2089087) (lf 119860995244116)) (node (lf 103366442524836) (lf 9298167940976811344076) (lf 3408183) (lf 103366442524836)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 9371954918370892693662) (lf 3490133)) (node (lf 6641530511650192507012) (lf 9371810785588751483038) (lf 128108474212521) (lf 17046683653)) (node (lf 8264866511433774596240) (lf 120410416439491) (lf 132507192074417) (lf 117659824472116)) (node (lf 15906218155) (lf 123709622493337) (lf 141303956250817) (lf 138553095848026))) (node (node (lf 79790579942186610048679940) (lf 103916399583387) (lf 9445746397716005191840) (lf 3375461)) (node (lf 101715631349897) (lf 13624729795) (lf 15839346858) (lf 15436144742)) (node (lf 125905692598437) (lf 7449862223) (lf 1892567) (lf 109963645616186)) (node (lf 12819243183) (lf 120960977551514) (lf 3383707) (lf 16644964464))) (node (node (lf 1302663) (lf 103916399665325) (lf 1892455) (lf 3457393)) (node (lf 6241361941) (lf 8412670172895966150788) (lf 132507057823949) (lf 14362484822)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 1040475) (lf 2031808)) (node (lf 132504104607917) (lf 121510733455565) (lf 3522851) (lf 132504104607917))) (node (node (lf 10134659219) (lf 69823216672815) (lf 57731139051561) (lf 12080685108)) (node (lf 14966595743) (lf 12101532530700077023240) (lf 16040911055) (lf 16644243480)) (node (lf 11745468587) (lf 120960776315076) (lf 17249067199) (lf 16644735060)) (node (lf 1499191) (lf 1826911) (lf 3522871) (lf 1499191)))) (node (node (node (lf 1122437) (lf 101716973658265) (lf 1585320401457348640) (lf 3424599)) (node (lf 47830836371475) (lf 106115691389089) (lf 136904835670185) (lf 11275395112)) (node (lf 93469629776035) (lf 14027432139) (lf 9445818464107210014928) (lf 131953475846196)) (node (lf 12684992677) (lf 123709622395033) (lf 9482770506747171569856) (lf 16644833376))) (node (node (lf 7379382255801213173892) (lf 855787295844155546) (lf 1876069) (lf 3506533)) (node (lf 7969822190145161576584) (lf 55531042086981) (lf 62129722662989) (lf 16912539772)) (node (lf 8412490009117514285188) (lf 13893198023) (lf 17249018073) (lf 126456320278586)) (node (lf 12819226791) (lf 68725987057755) (lf 3195149) (lf 17047683198))) (node (node (lf 1695903) (lf 139100906021021) (lf 13208364209916567142438) (lf 3187075)) (node (lf 14832345243) (lf 56630687883331) (lf 139104127590605) (lf 15302008932)) (node (lf 89464347826477860678582308) (lf 8265082710607389065360) (lf 1711436585126035516) (lf 119860189937736)) (node (lf 8855301943827497320592) (lf 139103053766813) (lf 3211569) (lf 8855301943827497320592))) (node (node (lf 1220629) (lf 106115691405471) (lf 128108608659657) (lf 1572997)) (node (lf 12819095703) (lf 128107132035269) (lf 9372026984762097385646) (lf 12886278184)) (node (lf 102816082649251) (lf 990910679573102740) (lf 1153061708313116862) (lf 123159664394326)) (node (lf 12819308727) (lf 69825498701911) (lf 3277119) (lf 12819308727))))) (node (node (node (node (lf 1204357) (lf 31339772715033) (lf 140202833862875) (lf 3424585)) (node (lf 117108257235091) (lf 140200686117023) (lf 136904835915945) (lf 15033475168)) (node (lf 10625473221738958618640) (lf 8560262138234951729288) (lf 13577312604388730732592) (lf 16644374568)) (node (lf 1417261) (lf 1540282755446259734) (lf 141304224751857) (lf 138552827412566))) (node (node (lf 188423) (lf 136902151184537) (lf 123709890961617) (lf 3318163)) (node (lf 7896026205551489900678) (lf 9445602264933595545776) (lf 16040960203) (lf 1572999)) (node (lf 95119098552483) (lf 14832771277) (lf 2089209) (lf 12886392886)) (node (lf 4228259887) (lf 122610379350219) (lf 3195139) (lf 16644866148))) (node (node (lf 1679517) (lf 68723570810925) (lf 130307766132933) (lf 3457383)) (node (lf 120407194820755) (lf 117111747322053) (lf 16175177901) (lf 12080783412)) (node (lf 56628003282983) (lf 16040845519) (lf 141303956185305) (lf 14228652116)) (node (lf 11215841098488869093392) (lf 68725987057741) (lf 3162383) (lf 11215841098488869093392))) (node (node (lf 401425) (lf 139101174472861) (lf 57731273498697) (lf 3383707)) (node (lf 14832345237) (lf 8486466154191170060422) (lf 62129856897103) (lf 16912621692)) (node (lf 6789194545579406164104) (lf 186923151433796) (lf 140754468831420) (lf 138551887888456)) (node (lf 1387139475112755220) (lf 139103322218653) (lf 3506485) (lf 1387139475112755220)))) (node (node (node (lf 1335431) (lf 106115288719529) (lf 140202699612367) (lf 3391829)) (node (lf 117108525703317) (lf 7084410014100092207262) (lf 132506789388457) (lf 2031749)) (node (lf 123708011454621) (lf 120410416455883) (lf 132507192107185) (lf 12886376500)) (node (lf 11879686315) (lf 119311441764505) (lf 141304224686273) (lf 126458467762266))) (node (node (lf 1630343) (lf 1531963) (lf 141302345375905) (lf 3473761)) (node (lf 10330428900450345598996) (lf 9445602263833815416992) (lf 15973843146) (lf 14630838362)) (node (lf 125905692565667) (lf 15906611405) (lf 2089191) (lf 138550679928886)) (node (lf 7449600047) (lf 122060556427466) (lf 3482023) (lf 16644882534))) (node (node (lf 1302673) (lf 106115557187757) (lf 129757943210148) (lf 3375473)) (node (lf 981871590655615122) (lf 7822338331541218279556) (lf 16980484301) (lf 1573009)) (node (lf 96218610196643) (lf 62128917192781) (lf 1040509) (lf 15302393956)) (node (lf 132504104607919) (lf 123709890977997) (lf 3375385) (lf 132504104607919))) (node (node (lf 1450129) (lf 9298023808193998979228) (lf 57731273269289) (lf 1187973)) (node (lf 10805829787) (lf 40136939708425) (lf 17114734831) (lf 12886147096)) (node (lf 8560118009301034123400) (lf 121510599237829) (lf 1720444884026638398) (lf 123159530176596)) (node (lf 103366442524820) (lf 8265136760400524181660) (lf 3424567) (lf 103366442524820)))) (node (node (node (lf 1597603) (lf 106115288703145) (lf 9371950412022486253726) (lf 3539285)) (node (lf 7822122132367603810436) (lf 9371810785588483047582) (lf 136905372803273) (lf 17046741118)) (node (lf 1306066984232058915) (lf 14698537163) (lf 141303419347177) (lf 119858847760436)) (node (lf 11879686309) (lf 136903762026697) (lf 141303956119745) (lf 139652607492186))) (node (node (lf 79791760533807327459983364) (lf 105015911211163) (lf 9445746397716005126304) (lf 3391845)) (node (lf 7969714099905612644488) (lf 111063963566275) (lf 15973564586) (lf 16107233392)) (node (lf 125906229469349) (lf 14027448523) (lf 1761463) (lf 117660227125306)) (node (lf 16040468655) (lf 122060489179290) (lf 3178761) (lf 138554572243056))) (node (node (lf 1433735) (lf 103916399665309) (lf 1612349146718330950) (lf 3482023)) (node (lf 10805813403) (lf 8412670172896167501956) (lf 132507057823917) (lf 14630469649)) (node (lf 8486322024707362447494) (lf 123709085556937) (lf 1040443) (lf 16913006716)) (node (lf 132504104607913) (lf 139103053766869) (lf 3457321) (lf 132504104607913))) (node (node (lf 10403094675) (lf 11732696719070832476190) (lf 62129453998121) (lf 12214902838)) (node (lf 10671579287) (lf 12101532530700077006856) (lf 16040911023) (lf 138548666662936)) (node (lf 102815948431523) (lf 120960776315028) (lf 17114718399) (lf 138552693194836)) (node (lf 1396149973103861798) (lf 53332690034775) (lf 3178813) (lf 1396149973103861798)))) (node (node (node (lf 1220741) (lf 136901614280873) (lf 1585320401457250336) (lf 3473751)) (node (lf 47832446984211) (lf 141300197744825) (lf 9150666052579048063176) (lf 12080701492)) (node (lf 1351717) (lf 13758980293) (lf 9445818464107210014896) (lf 16644472884)) (node (lf 15906218149) (lf 136904298930329) (lf 9482770506746634698944) (lf 138553498501216))) (node (node (lf 7379454313395251101828) (lf 103366643761306) (lf 1603340847951945796) (lf 3539301)) (node (lf 7969822190145161560200) (lf 117111478853827) (lf 62129722662957) (lf 17046683655)) (node (lf 8412526037914533249156) (lf 14966972619) (lf 17249018041) (lf 16644522042)) (node (lf 16040452263) (lf 68725718605909) (lf 3244301) (lf 139654889193596))) (node (node (lf 1695919) (lf 106115557138605) (lf 16040927463) (lf 3219847)) (node (lf 10805813397) (lf 56630687948871) (lf 139104127590573) (lf 15436226662)) (node (lf 89464347826474012186542088) (lf 8855378520966094717072) (lf 141304224653533) (lf 123158724870216)) (node (lf 8855301943827497287824) (lf 123709890928845) (lf 3375413) (lf 8855301943827497287824))) (node (node (lf 46732801122323) (lf 140200686117051) (lf 128108608659625) (lf 13422862408)) (node (lf 14966579351) (lf 128107668906181) (lf 1974385) (lf 109962437656616)) (node (lf 11745452195) (lf 1761367) (lf 141304359002361) (lf 125358687682646)) (node (lf 12819292311) (lf 53332690001951) (lf 3350935) (lf 12819292311))))) (node (node (node (node (lf 1335429) (lf 31339638497305) (lf 123710025195679) (lf 3457353)) (node (lf 99516339626131) (lf 105015911309471) (lf 128108608430249) (lf 15301910628)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 132507192107241) (lf 138549740404776)) (node (lf 3288703013) (lf 14967054551) (lf 141304224751841) (lf 139652339056726))) (node (node (lf 1122439) (lf 136901614182553) (lf 141302345474265) (lf 3375457)) (node (lf 7896026205551422750854) (lf 9445602264933595545760) (lf 16040960171) (lf 13422878792)) (node (lf 99517145063587) (lf 15906513101) (lf 2040039) (lf 116560447045686)) (node (lf 7449485359) (lf 122610379350171) (lf 3219847) (lf 138553766936676))) (node (node (lf 1679533) (lf 68723570810909) (lf 130307766132901) (lf 3506535)) (node (lf 120409073901723) (lf 125907840344261) (lf 16980484325) (lf 12215001142)) (node (lf 56628540153895) (lf 8781650092566125297862) (lf 141303956185273) (lf 14362869846)) (node (lf 97318524526761) (lf 68725987057693) (lf 3211535) (lf 97318524526761))) (node (node (lf 663569) (lf 139100905971885) (lf 57731273498665) (lf 3441023)) (node (lf 14832607389) (lf 8486466157489772093574) (lf 62129856897071) (lf 17046683665)) (node (lf 8560118009301034123428) (lf 186923151433748) (lf 140754468700348) (lf 139651399532616)) (node (lf 1387141674136010772) (lf 139103053717709) (lf 3522869) (lf 1387141674136010772)))) (node (node (node (lf 1597575) (lf 136902151184567) (lf 140202699612319) (lf 3424597)) (node (lf 117110136316053) (lf 9371810785588751548590) (lf 136904835899593) (lf 16912449541)) (node (lf 123708011454617) (lf 120410282221763) (lf 141303419363561) (lf 109963242962996)) (node (lf 11611234469) (lf 136904298930391) (lf 141304224555201) (lf 131956025983066))) (node (node (lf 1122313) (lf 105016045559979) (lf 9445746397716005191888) (lf 3490145)) (node (lf 10330428896601853558792) (lf 13356277955) (lf 15973843114) (lf 15033491552)) (node (lf 125906229436579) (lf 8707854109071898132676) (lf 2089175) (lf 139650191573046)) (node (lf 11879702699) (lf 122060556427418) (lf 3514795) (lf 138553901154406))) (node (node (lf 1433745) (lf 106115557187741) (lf 127558718357668) (lf 3408241)) (node (lf 4093911069) (lf 8412634141899923931268) (lf 16980484269) (lf 13422960712)) (node (lf 127005875314855) (lf 62128917192777) (lf 1024091) (lf 15436611686)) (node (lf 106114751766697) (lf 139103322218715) (lf 3490073) (lf 106114751766697))) (node (node (lf 1712273) (lf 1564735) (lf 62129454227529) (lf 10201636888)) (node (lf 10805829783) (lf 12101532530700077023300) (lf 16175194319) (lf 116558433779736)) (node (lf 8560118009301034107016) (lf 119311307415701) (lf 17249067247) (lf 126458065109076)) (node (lf 101167217803412) (lf 9298167940976811344028) (lf 3473719) (lf 101167217803412)))) (node (node (node (lf 873787397950718084) (lf 106115288703129) (lf 1843297) (lf 3359063)) (node (lf 7822230220957683957892) (lf 9371806279240076607646) (lf 136905372803241) (lf 1187975)) (node (lf 11208532131) (lf 14698504387) (lf 132507057856689) (lf 123157382692916)) (node (lf 12685025453) (lf 136903762026649) (lf 141303419248833) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 104466222637226) (lf 9445746397715736690848) (lf 3424613)) (node (lf 7969822190145161576596) (lf 1613893) (lf 1941613) (lf 2031751)) (node (lf 125906229502117) (lf 14966989007) (lf 1144050660230742198) (lf 119859250413626)) (node (lf 12819226795) (lf 1810525) (lf 3211529) (lf 139654083887216))) (node (node (lf 1695879) (lf 139100906021045) (lf 1612349146718330918) (lf 3252619)) (node (lf 10537361557) (lf 1630279) (lf 139104396091597) (lf 14630920282)) (node (lf 8486322024707295297670) (lf 132506252353741) (lf 745531) (lf 17047224446)) (node (lf 7084346957107568115856) (lf 121510733455517) (lf 3522857) (lf 7084346957107568115856))) (node (node (lf 10403111059) (lf 106115691405495) (lf 132506789404901) (lf 12483338298)) (node (lf 12819095707) (lf 128106595147973) (lf 17114718415) (lf 139648178307096)) (node (lf 11611234467) (lf 118761551593620) (lf 17114587327) (lf 139652204838996)) (node (lf 1396149973103861782) (lf 69825498701915) (lf 3277117) (lf 1396149973103861782)))) (node (node (node (lf 1351813) (lf 136901614280857) (lf 1585320401323032608) (lf 3490135)) (node (lf 47832447049751) (lf 106115691323553) (lf 9150666052579048063144) (lf 12214919222)) (node (lf 29140078370853) (lf 14832738507) (lf 9445818464107209818288) (lf 138550545711156)) (node (lf 15906349229) (lf 136903761928345) (lf 9482770504547611443392) (lf 139653010145376))) (node (node (lf 9887797121271134814212) (lf 104466155389082) (lf 1603340847951945764) (lf 3359079)) (node (lf 120407194837147) (lf 125907571876035) (lf 16175177957) (lf 17046757502)) (node (lf 8412526040113556504708) (lf 16040714443) (lf 16712016089) (lf 138550948364346)) (node (lf 16040583343) (lf 53332555767885) (lf 3260685) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 106115557138589) (lf 1071984270166769830) (lf 3416479)) (node (lf 12684894365) (lf 113812943986883) (lf 9298240007367613317292) (lf 16107315312)) (node (lf 89464347826477860678565896) (lf 8855446076609906966672) (lf 141304224522429) (lf 126457259802696)) (node (lf 1482805) (lf 139103322218709) (lf 3391797) (lf 1482805))) (node (node (lf 46732801155093) (lf 106115691372719) (lf 136905372803303) (lf 14228168788)) (node (lf 14966841503) (lf 128106595131529) (lf 13577312605488510992464) (lf 116559507521576)) (node (lf 12550791339) (lf 188022797295686) (lf 141304359002305) (lf 126458199326806)) (node (lf 1515577) (lf 69825364451415) (lf 3547567) (lf 1515577))))) (node (node (node (node (lf 1597573) (lf 106115288719541) (lf 122610245099727) (lf 3490121)) (node (lf 117108525670547) (lf 140200551866543) (lf 136905372803301) (lf 15436128358)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 141303419363565) (lf 139649252048936)) (node (lf 4094042157) (lf 999917878962077846) (lf 141304224751809) (lf 123159932829786))) (node (node (lf 1237127) (lf 7084382990303170461848) (lf 141302345474257) (lf 3408225)) (node (lf 1253401) (lf 9445602264933595480224) (lf 15906463915) (lf 14228185172)) (node (lf 125905424130211) (lf 14832738501) (lf 2040023) (lf 119858981978166)) (node (lf 4228243499) (lf 121510733373595) (lf 3227907) (lf 139653278580836))) (node (node (lf 918828892453732484) (lf 11658900734477227884572) (lf 128108474179749) (lf 3539303)) (node (lf 120409073868947) (lf 125908377215173) (lf 15906676941) (lf 12483436602)) (node (lf 56628540137507) (lf 1712209) (lf 141303956054201) (lf 14631305306)) (node (lf 106114751783085) (lf 105181121531399715726917660) (lf 3260687) (lf 106114751783085))) (node (node (lf 1187977) (lf 139100905971869) (lf 62129454243913) (lf 3473791)) (node (lf 4228112411) (lf 8486466157489704943750) (lf 69826572574767) (lf 17046839422)) (node (lf 8560081976655523119240) (lf 186922681532436) (lf 139104060407996) (lf 117661971955796)) (node (lf 103915996881045) (lf 139103053717661) (lf 3359031) (lf 103915996881045)))) (node (node (node (lf 1335443) (lf 136901614297257) (lf 8265145767599913156766) (lf 3473749)) (node (lf 117110136348821) (lf 9371810785588751548574) (lf 136904835899561) (lf 16912523388)) (node (lf 7084274890716363292816) (lf 14698520779) (lf 132507192074449) (lf 116560312827956)) (node (lf 12684992683) (lf 136904298930389) (lf 141303956250849) (lf 16644784218))) (node (node (lf 40134926082057) (lf 105016045559963) (lf 8302034753247350751392) (lf 3514795)) (node (lf 101715094446217) (lf 13624713411) (lf 130857723052202) (lf 15301927012)) (node (lf 99517413531813) (lf 7449731143) (lf 2089143) (lf 12886425658)) (node (lf 11879702695) (lf 999920078253801626) (lf 3547567) (lf 139653412798566))) (node (node (lf 1695889) (lf 139101174472891) (lf 129757741613220) (lf 3441009)) (node (lf 4093878293) (lf 8412670170696942895236) (lf 139104396091621) (lf 14228267092)) (node (lf 127005338427555) (lf 123709085573321) (lf 1024059) (lf 16107700336)) (node (lf 132503030833321) (lf 123709890977949) (lf 3277089) (lf 132503030833321))) (node (node (lf 1234000593027235859) (lf 69823216705591) (lf 62129454227497) (lf 11275378728)) (node (lf 12819112095) (lf 12101532526851584983048) (lf 16175194287) (lf 119856968712216)) (node (lf 102816082665643) (lf 121510330671253) (lf 17249067231) (lf 131955623329876)) (node (lf 103366241058964) (lf 9298167940976408625308) (lf 3506487) (lf 103366241058964)))) (node (node (node (lf 73733) (lf 136902151184565) (lf 1585320401457348688) (lf 3408215)) (node (lf 47832447000599) (lf 106115691421881) (lf 132506789159081) (lf 10201653272)) (node (lf 11476967587) (lf 981897982156300482) (lf 132506789224625) (lf 126455917625396)) (node (lf 15906250925) (lf 136904298930377) (lf 9482770506747171700960) (lf 126458870415456))) (node (node (lf 6198790635083801870468) (lf 104466222637210) (lf 9445746396616225063072) (lf 3457381)) (node (lf 7969822186296669536392) (lf 55531042054213) (lf 68727060930661) (lf 16912449543)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 17249018089) (lf 123157785346106)) (node (lf 16040452267) (lf 53332555817045) (lf 3178765) (lf 16913465468))) (node (node (lf 1433759) (lf 139100906021037) (lf 1612345848116068390) (lf 3449251)) (node (lf 12684861595) (lf 56630687899719) (lf 139104396091565) (lf 15033573472)) (node (lf 1384489) (lf 132506252353737) (lf 2072701) (lf 116561655005256)) (node (lf 8855234388183685070992) (lf 139103053766861) (lf 3178801) (lf 8855234388183685070992))) (node (node (lf 84672462880915) (lf 106115691405487) (lf 136904835916005) (lf 1572869)) (node (lf 14966579355) (lf 119311039013061) (lf 17114718383) (lf 102265856147496)) (node (lf 12550774955) (lf 120960574849172) (lf 140203773386943) (lf 119861129461846)) (node (lf 1396146674501730326) (lf 53332690001999) (lf 3309885) (lf 1396146674501730326)))) (node (node (node (lf 1613957) (lf 106115288604825) (lf 123710025212065) (lf 3539287)) (node (lf 87421443301523) (lf 141300197744817) (lf 9150634525732254580904) (lf 12483354682)) (node (lf 55528894308389) (lf 15906480331) (lf 9445818464106941382832) (lf 139650057355316)) (node (lf 8707709976289488486564) (lf 8265118743802991411352) (lf 3162371) (lf 126459138850916))) (node (node (lf 1679505) (lf 1548349) (lf 1603338648727093284) (lf 3408231)) (node (lf 120407060603027) (lf 125907840311491) (lf 16980517101) (lf 10201735192)) (node (lf 1368103) (lf 14966972615) (lf 16712016057) (lf 139650460008506)) (node (lf 1450033) (lf 68725987057749) (lf 3293453) (lf 1450033))) (node (node (lf 139273) (lf 139101174472885) (lf 1908841) (lf 3441021)) (node (lf 14832378013) (lf 127007083520195) (lf 1957999) (lf 2031761)) (node (lf 101716705222821) (lf 8855446076609772716176) (lf 139104127525053) (lf 131954818023496)) (node (lf 1387141674337476644) (lf 123709890928797) (lf 3424565) (lf 1387141674337476644))) (node (node (lf 46732801187861) (lf 106115691372703) (lf 132506789404873) (lf 14362386518)) (node (lf 1318945) (lf 8560262142083443769540) (lf 13577312605488510992432) (lf 119858042454056)) (node (lf 12550758563) (lf 188022797295638) (lf 141304358904001) (lf 131955757547606)) (node (lf 31339772813353) (lf 123710025195735) (lf 3375433) (lf 31339772813353))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c24385208c23184440481e08dab01ac03482170ff5173e3e586088b8f1b5436f85230aa21b9a081c0490b8e19242e781028c5b18bc316488b82fe08f2444c8310c49192e331864a910f13e42554867811a02ea42dc2d510cd20ce03c82b506e91b0608f843c8bcf20cc2f3466b80d601a42b5826d0aa6216a025c87b009516c623b84f8807f01b4033803f0cd60c0418282b508be1b04246863d0db20b442d887bf0c62221625a843a91070d8c3fb86089103161c365487f80fa078a360c45f09321b040a2845490fb0d3420b487b8a4e1b7a43cc6570bd521de33286418cae190243ac06d00d612fc290487385ae18561a6837d0c2a16c4312841690e31874437c62f0bdd212e16b82b706fa1f3c1b1404b8dbe013c02585230dce104420983cd0a961b8a2f1c1e31096178a436c09706fd21ae30480970b6218541bf486590ca0782434c06d00d613ac25f851c90cf137c22948659062176a431c3cd0ac9218629486c490bf0d34281485d85ae115a42dc2a7049e1b1a42cc14508ad172e2f386630b9517162e2804890af025c1c047c985ae0d3427e864b0cc61f2242ac07d06cd16de2db803c90a70fc42194851873a1afc427c07d06c9203615b843a8b43203421d459f8b42167a426c2d706f9212e2d6836490930adc21d863706c5211e157831b05a120562c58845101e135440a48458aca158c1f3881e901f098c4074843864a0c842244841828e0c5a41fc327059520ee19382d08ebb1d7426c84db107520f63ae84d709aa20ee3eb804704c615923aec5610ac609843eb47018f0a0e243ba46fb8df61d7423887008df7118c23286fa8faf0f643eb4399873210d240dc0df0656206a41cc52103661462302c6530c0920de0cc8046906b15942b181eb01c61f1a419c6630c61186632b86189063198c30a482f8fee18c22fcc5c70c9217e2416c4bf0ac120ae16b8452905312f4225482786de07ba32ec24903d1182e305865d0c4d209612a85669047031c11e45d589a2011a2d7c5af0ba9208640687f2903f135440d481d89c2118422a45f38be6091a2eec65d0bb918ce32e86329037135c02345cd8c5e173240cc2c306e1205e25b84610879174e16480468b5716ac2e94407880e0c4c1d9481587ca1582409c315076517962d785e4902308840e9816a901f098402345ad8b5a1842406c3670c6f18dc329860e90170d9c0f18611101318bc2f148078c02201632e860a90071fa42f04801826607a23ffc5ad0c0d1ff626285628ff7097c15547f983fe05140f184570bb61fde331863c8feb0c9c02347f3856e10fa0a3c31d028d1fae226844b0652134c02347d582fe12ca3e9c31f0761051e18f85608137027404d81468fa3194c32145a38b461f4c3ce45a38fd61e6c2d187d502fa05fc0bb86d70d5a1a0c2a887d10f0e0c54189830f002a017402380c707b21fc23e9c7eb0f361f4c3f5879b0faa168c25385670faa168c25387eb0f3605dc36b8683063a011c06c87f28fd7168c3ea817d02fe05dc36b86ad0d06152c2a6879d0f0e0c54189830f002a017402387eb018e0a2407282368fe7158c2b882368fe308dc07e83ac8fd7168c3ea817d02fe1b5c35686830a9615343ce8787062a1fac00a87ef818e0eb23f6c279046d1fa62d5863683eb025c0fa47e5828a07ca3eec09700fa0dfc1b287cf8fd218522d1c7d502fa05dc36b86ad0d061f742d1879d0a9615443cd8787018a030402e87c7008e12ac1eb83430755168e3ee87d502fa05dc36b86ad0d06168c3cd854d0f0e031406087eb0f9e011c1d587e1865612aa2d1c7e50fc2168c2b247e18fba1f9436b868301b21f1c3f0856d0ac51f8636b868301b21f1c25547dd8fe21f943f083b30f0e15443ce854d0f361fb43f7855b0fba15e23f7c7e50fc20ecc3c385510f3a15343f7879a8fe31f543f287e107661e1c2a8879d0a9a1e6c25287ef8b46158a3f6c2370ae215923f0c7e50faa05f40bb87e10f0e15443ce8575046d1f8636b86ad0d060ec43f5879d0a961e6c3f083d9008d1f963ea817d0dae1ab411887e50f3a1f4c3cd854d0f0e0ecc3f5c40d081601722d4c5a90bba07823f4c5b10c111f9e2278449091e04da3f2c7d5046205dc36b86830a9615443cd878704b2011c3f0c3d707611f5e1eb80468fab1f5411d86ad0dae1f5c3ce87e10f9e12cc25687d50d061f7c3cd854d0f0e0c4c02e87e3850e08f23f0c7d70f3a1f54144823c8fbf09643e347d78faa1b5c341854b0f361f5c11d87d18a961e6c12c87d08faf12c43e3825904751f5636b86ad0d061f5c06b87d5018a1f643e7879d0a961f443cd87c709611f6625684b3033a0c7c02347d58faa1f5e36b86ad0d061f7c06280c1046a1f5c25684b30f8e0c4c3cd805d0a961f623efc7870aa21e7411a87dd84f61d223edc1b902311f66143879c8faf03d436b86ad0d0606f402e84f5067a1e74258854b0aa21e6c3c380c10f8d1f563c3854d0f361f4e12787488fa31b5c341854b0aa21e6c3c38257061e011a3e7c4f709ea01722e2c5c50b7300f42d2c5a50b71167e2cf80008f9b0c5425847cb8cc6179a3e4c63d08a51f1e26684cb008d1f1618987c388160eaa32dc249046d0c4618882b28b4715f43a44147828e052400080490b46196c2e247c18b8a01223dfc2af09551ef604683748f471e8c3d584610f61) (ReplayFast.packedGroup 6 0xcd419f8304907f05fc403434986960d242e2483d811e09740f54383812e0e0a1dcc79d07721e4a41dc1b70376046241ac8a9095520be02d833b09661a640c0481b867e0cec15940a381f6028a400c26f0e451af607b80c88d731c1c3d788590e591ad61a184f90d67015c20846b180aa014420845138a1a144c25546af8a9e1ab62a5873e8d570dfc033c87103ed009603380248d470dd407183708097012c1e886a28d5315342a787348d3f003c34f46a780860322352c4ab0d321372344c1170d111a8e1d183d50d32011a34fc08903da07ac0cc81388d3b0c5418783a3059a0dc234dc31505651a66255819109651a260c681368c1b119430640158d12005234bc67f0d491a3e33e86a28d0319e434f46718ce61a72337c68f0d35195634186988c931a2c34b462f8d26195230ec67b0c9117f6338862e8bf719b430e45d18d0e17f22e4c6850bf5170633785d080d719d42e4405f8d02170202ec01d100100e60d6806a804b00640124037803200da018c0190071005e02f80168043017c01840178042005a018c02100610036006805c8017002c02e40098012017200ac6b300291a9635480148d471a9c00a469f8d46005234ec69d00291a6e35c80148d331ab400a46978d6a005232ac6bd0029192635280148c5f1a6c00a461d8d2e00522fec6b1002917ee35780148ba31a6400a45c98d3e00522e0c6ab0029014e029801480a3014400a40298052005202ac0550029009e0138014807b17ec01e45a78c92169a000c6550001044e2fe811280df17f403745bd8c5e1872089c5d1022501be2e4806e807b170401e45bb8b7600f22d3c5bd007900062d3800084e71384139409b88c62122011c023013501a6034881a901b119c406458b8b1620f2360c2251101070e112882e80c71194360403380c6070a00bc017006500c600b803090030634437476f8b0e225a376c2170cb901ae03586ec8da3084c400406d80da1b42173c01f107d0b9600f883a805700ac17342e380560b8a170c02b05c90b3e01582e08077007c1674025804a00ea1afc06d06bd0d66036835886bb01b41ae435b80da0d6a048c01b0121024e00d809283af01ac0eb41d580d607520edc06b03b5043e034810e806f009401b4039804a00e2088c0690221028601380a08147009c05141538052054a0a8c02902a1029601380a48597007c16541d980d607620aac02902a90b4600f82d0859b007c16642d3803e0b4a09ec01d027904e600e81388277007409d4137803a04da1a3c069068d025600d80948e1f007c42346ed83160762367c4c70895198e07283ef008a09aa2f5c5eb0ee1198618983aa8bf30c4c25845eb90d209ec3ba86cf0cfa08842f581d30b2222e42fc45eb90d209ec3ba85eb0ed6164c2a585510ee61da432bc24f10c517ae2f5889f0ee517ae3b7886110d209d4392827b0eea09b4292876d09c2149c3b383f90ad6198433186250cca195c2f582210d9e19f412788350aca1c3c1da887d0eae2204376489f90d209ec44f486190d209ec4304835849e20d245cc24f10360aaa45bc343066a147a45ac51b066e1482278c31309e212aa459c31306891bb637688b1840207d2457c035017522b625383b08bbf195c2ef48ab81ee08da40dc56310361592454c4c10986011a453c7c70ac5170e0bb82348093170c02448a5864e113a0d5c1ab035207ca311c177033d16fe01e86230b7d21a64348770914710a429048a18a360c9428f489981e20aa2434c67d0d9e088443488990ee6148c44fc54b0ee9227604b820103ee21c41c14899849e158c2b282a3054a065c19580df008d16960e1803d0b4a176244bc24f0ac5220624c8875873a152204ac07301aa0252437c117027921a629188618b0e21462fc8774905f00d41ce80b88ca707dc08d813f02c9192e0c682348bf3152c3b9427389c6139402485f904e5190e0bf823486030b54180434781d6034c0884301868e0c0231ec4fd0c9618f222cc65309be190c22c480184922002404c2c50891201e11e823501ae1f622eac4d30ba91fee1e98565051f0eb41d5819d01ae051c023428d851e015c14646dd87ce0f9402346db87c20f8c02346d983da07a407080928da30c941ac46cd8d460172306c11f0c1a1b0234ac6b500b9196606b83b08b8719642e1460d9006077a2e3c453105e10ea027c01b003e0dda026c3630c6e10fa01fc7fb0dba149436d86950db2118430686d10b8e22641e986cf079a1b5c026804f076a148c37384f907f2138442588930d9a0b5401f88608d2b18343fd86d10b8e22641e686d70a4a1b6c1bd806d00ce1a5402783b5112e1b3416b85230dce21bc1fc88088c1b148c30646d588c20adc335c2ed100e0d8a306c8991102149436d87fb0dba1b9c27085c711320f3436b86d107f20ed41e986cf0d961b5433586c30cca198432b86630c1a1894428886f0d991fee44c858310d2171c44c83d30d9e1fec36c85830da20f3436b85250db60ed4373887507f2124c42586cc9137118421d48998dc6223e2a5888e912f12341838305057a0b9a43dc6570c1921be36e86e707f221f231ac6570c691b4643d86d08c0f21bc30346038cae180a2f8c5fd0be1203625b880c912b0b5c449c37d08a622463e8861a911f148c37346518ca61942446c2d7069a0bb2404c88906f91fee267806d00d6)) (q (ReplayFast.packedGroup 6 0x1a600180688dbb000c36e45d58006175236dc0030db51f7e00188068fb3000c45446d980061b623ebc00310891f1e001881e8ebb000c40a469380061d72345c003101d162e001858a8d0b000c3eb468380061faa33fc0030fcd011e00180468cfb000c3ec467b80061f1a33cc0030fbd19d607280d9047109ce0ff82728ce7063c258466d831a06022fec0d9019517d607185cb83d607bc10d81388b1b15942a1c0e303d50986001826086ff0fe420b41a9821e10ca055c1430352115203dc37f00f602aa130c58d04c1142624a85488a031424219448385ae0df61f9837c829b120c0a6438b87560de61a184aa80071a2c294800280f703fc429406f87760d92001c0030cf1007e1a68500803b01ec037401b87160dd200cc1bd052500560be87e2800f03b4052400582fa08f2001c673000e0014001801d123a1a4c33a868b0dda17f4342866f049e161c2b283b5002a0de443185f500be17ec491884f07fa21aa00ac6750006001400386850cde093c34585870aca007437685fd123a1a4c339801f0036005400c85fb06ea1a0c1da8007000a000c492867c802b1a0c33f824f0b0e15941da80050006001c00e86ed0bfa150c3368395073a19f400a867a8a87001c0028003120e1a3c2a1855100bd02b605685cb03ed227616b889c924b248c483c3f90fb923161df83628d0b24742a586928beb0e6c48345a78b22124c2a44471823e11c43f94543803e006c2a14105848e169c2fa401587f2007c0038005000600742b28563076a0054292844d0d0a174200ac3f9002a231200cc01b0032000c1118527017602dc08280a49247149c34b49078446241a1bcc007000a000c347838f06f1241e00d8019120d19d648e86930aa619d214bc1ed052e07ba2f8c5f103ed248614c8430923f03141d6491d800e001400185230c91246e12782349197137c2b5486587e621f2308c17d0959150e1e9837686d318441b442cf80b20b3a217c4330a8610ba343c07d10ca21b200ac007000a000c42582b70d0e0d8c23e880511960052026c2b7023e0132342c84b0d09245619d83b0912313242638046906f02340f543818702224422b47f589260c1a303c26504ce011a2e7c5630ac2099413387f48a83158c2b0844b01ca20da177c04f07a615942b0825704b20ca402341ab83561d943aa85270f0a14943d782d70a820ad4294872d03fa088c11086f50e0e025c0a2846b005e07dc30382ee835706ac3d38541056a14a439685250f5e149c3c281fd058e1dd43aa822304421bd4383809700fa05140fb85cf06cd06ae2a082b50a521494293878503fa24640d5491186ae0c1247ec2ad005522f61ab843683571ebc39686e50d761c1c0a2811f08ca237c318863b0fee1f2c2d786b908aa07dc0ad82d705b606ac04e809711f9150645e85408b5316a42f445418a821bd448885270f0a14a439680970a4a1ebc0fe89150bb61f2c0fb81450e0e24661108754922f08dc11e818f04d5245629f81fd03c6046c22687550f4e088408f8706922708dc0c7823c922301e403e83750ee909ce2308063028a18c43fb87cb08aa07dc0f980e904e5243e075842e8d3b24041e488e7075a1a741d8490d81e2043a485c5a30aaa1cda484c1330992131c0f481ed01c2011a36bc54f0b461cda107c6d70016002432a40a181e602820a6c14d041e05a22e9c37306ea03942e94027801600340134907821a02ea405c11f101524160e8851c92070bd415682cc92030f241b9480b840a01f415b880a84c3098c1f1826091ff036c21b43798036007c33e83dd06f1098613188a704c21b6a47ec0490b66005a47dc2b909721fea0a0c14108a923e615788a586360b32373c54f0aa61b9c3dd88a511ef161c3aa48f191e20bb2452c5530f711436452844f0896143424487bf059523d61e9837291e70c6c1d843498896113c24682ca80cb01941a448f1906217fa474c8e9075523be25e844891db113c475c689096123a607b83b091cf0354039809091cb13142b348e391761f02373c22b0d5e1b9a361c6c30012003400585fc91c3149c42348df88ca10fa2e0c00b0b812376005864891b70b1c1b848d985820dc246bc07b03c923361da88cc89b715942b184db0fad23561fc837e8dcf1b9c2a987ba8dcf21842a986e691a7131422548d18a4a1eba467c61106c91b9e3aa86e70d2619620d4c1a503520562466c23f0ac9232e313887c919313843a648c78a521c8a33fc5270cfd23162628684918713142b048c182ea12b2014c00d001200a245fc4c9089d21c626287a68ff7047c220428f8aca0a3c2b0465984c60f5c1ec8870809f0f4c2b084c507a615942b0819d009e1fec32c80e1008e051c1d880730d7919660ce83d3009e0dcc1bb839306520b3402382af0cb122f6111875491770f041de85b8906718cc2ee843f1066078a45cc44d0892066c09b484390860d62420c4c510821b742b0484189b6158c0cc818f089e12b425882c1067a2102305c60b06c5227e26285610ac6112419380e507d5225e03e83b706c92206111854887cf098c1f383e510e31f1c407856290df148c39d48698a461e3a430c5530aaa1e4a131c5610aca098c3e34859877a0ae41b145e380fa178a424c5530aa21cd2423c84710921e1c1fe877890930fd41fc8776908f1e743c283f30f2512be0b884ae866b) (ReplayFast.packedGroup 6 0x25a60d8851c92cf0024006862e832f147c28c819703a91a5e006800900161a5a0ecc16b02d2064c0ec4965808e0b241b841d78326075a1dec39107b60dca05ec405017904163ee887f02060efc1e083bd0242041233ac32b0b0e19d415380df008e258e0c882348ceb0cac0cb80470cea06b425f81d692c3088415182a5039a037c023425b84ba096c023490d875a0eac060830f008d237612b85c28c1710dc486842c87e70edc15b860b07e5236e09281e8915715942b084d50c0d0f9e2c383e682f705ec00548778afa0f9a437c24d0496011a3e3c25904ae011a2c4c5890f8d21ae0b98234894719ec2b3403f807e128a41ac03f106920fe01f883e908300fc4204853807e21aa3e3c03f0f8d1b1601f86c4900f00fc4034261807e0982001c03f00050bbe01f82ee8c0f00fc3034815807e2052407c03f101d0f9e01f83e68a8300fc2a045d3807e174a147c03f051d136e01f84da809f00fc0274659807e1962131c03f04c51fae01f87ea8fcf00fc3f347e3807e1f8a005c03f0015002601f8008801b00fc00646dd807e1b722eac03f0ba91b6e01f86da8fbf00fc3ef47d9807e1f623ebc03f0fad1d7601f875c8d2700fc349468b807e1a2a2c5c03f0b151a1601f86848d0700fc3414037807e00da018c03f0061011e01f80468cfb00fc33e467b807e19ea33cc03f0cf117f611d823501ea17f23edc03f07aa0f4402340dd81ba20da3d1c19902791a5601f800d11b917ce01f840b081a1a522e0c03f02661f6a283c431086a0c8c1ad4501807e214a22bc03f0cf612b221fc03f04b2095c11780470d0a0c3c1d7432f8a0e14020acc03f001a1702067c0fd115502ae0ff814508ca047c21f86310c761fdc3e585af0bca115422b81f303ee02ac0ac81df03c60cbc0748187019e01242f943db807e0f6c1ef80468f2315ac43b84548e530f441d8420984121c5e3dd858d8a9a1e4a104c54b0aa21e420fec7b30a961ed20fac03f04ce1c5446d84c50abe19ec26680d901c61c5c2c68237047607bc0fe817f023604e42e58209042608640fa878f0aa21ee20fac26d097e131425a81f50a561e8a0fac52d03ea10f43a541f58c621f2c394878103ea1bc238bc2670e2e1c54424886f0e7d257625884ab036e060246dc7170ac6095412f872e90d300fc0058009001a01aa38cc57309551c5e2aa82670e2a21a44304715807e0f5c1ec8607101d099e01f82670ac1163601f82550b1a203a388c03f0b0e1962386c2210a461c7c29287170a4e1c4438a870d093225742a446a3807e0b1c46d8449089a1a8c195819b008d1c56291871f0a121c6416b84e108ce114c01f85230e3e152c38e895f04c21c524afc6450b7a0fe4426495d8b0e256e2a5871c92b3051423584568a1308842c88508817b00fc1878047079e02f41d64957824e20ea47dc0f311f525561d98953846612c24a8c1bd036a12b24a7c0c104751b7e24b86de929b043421a494b85060a04361494981f201da495c92b007e058401b48af844a22ba4a3c18b03a9251601f8315061e030406380470946014a4a1c03f09260d5c1cb85a7085a088c11080370fea0c144a0c2ad05c924fe15b893d85ae118c2e343f387e6105a49dc0f9051524e61d983ab01b20322483c04107dd23ee03a80c88ebf118c230875e804f00fc004802686670c641d983ab01b20c8c1f7431986660c641ae48f18e1e0ecc1d580d9064e0fba2f7c0e104d5173623082d7056e0d34478884c80f7025c03e820103ea17a42f788050b9a16f41b283b500f516a62d481f4905f00fc005800d001219ba371c03502d91b7e01a816a8d0f06ec014c03f00510fb601f80d5008d0fa61f4804307d915a62b486e68a1b12f428643098612241a081c2010d0d0186030810288df11bc47d46cd868620ba0d5c523035519b608b866c814301d405046cb807e002c004800d0ba11b1e01f86cc8053002c014403f8dc61b7c365803f0b0e223c36385230dcd223e12785648dc7223c37149378b0e158249ac689046924ce22d84ac91c71394471493180fa08040f0488f911e1b7a2f8c5f10c8d24be2c88880925b045c09c4273896e09ca10ac215106d24ae3fa88fd060924a60aa8162924f0c541d549258282167a491c0c70475247606383b08c1b07fc30644e78c66185a138c27109ce15aa038c0bb017201c40524915811a0dca484c30511fa0c1a483c4c7057e12ac1a082b2840f09d410380d50cb5081e10381ea9153095411a48a58f7e2292453c011012522460bf84b090d707a4429c25104a6011a403c1ed03d2112c22680e10652067402347db900e112a251c4a303361f6c3ef484582fa08d40de84ac908308dc11e80e5031e011a41fc21b043a00da41ac32b01ca011a3e3c6c507c61b6c3e3881f84ae158a362c5650ac209643e342678cf6099c2b246718d8a002c004800d0ce1032e044808f01951afe48a83ac8bf71afc005800d001217ea1bfc34b077a0dfa048c0e10121173e17d82e68007000c2e742ef80060bba303c0030c0d009e0018026902b000c448480f8006229a1f3c00307cd201e00189088a83000c2a045d38006174a147c003051d136e00184da8cb3000c32c4029800600a2131c00304c51fae00188408fcf000c41f40538006014a358c0030d611f8e00188348097000c02540518006014202ac00300a9))) (q (q (ReplayFast.packedGroup 6 0x8bc03d827b05120a1c1938903059a0be40edc6c7081613d445940b382ee13ac2564003845e0a0c03d832705ca0b9c22382f508f2124424480b300060f3c07ac047004f25440bb84ad09620c4c27c4003864e000c4a8828b01ea009c1898954804f254429a838701f2009a07ac27503b607ec07a83ef0cc60304071823b00ee05fc3244003864e0a6442983ef00060a6c2ce40b3845e0b9417384890922111c03d832701660f3c34a804681670a1c13d81db040a02cc07ac685087e188a059c289050e0fbc06085b080f708bc19380f5088e254403d82fd050609f423b848f091a0d2401283c906de14a4146829501f203bc293829701661b9c39b87210dee1cfc38487310e721ccc374814507f2227217ec0130aea1b3407e800c85170e8c255834309f10a0e1b585ce84fb01ec4c8422984fa1eda03dc22f040a148c03d4205874615dc255407b81ea111c1178327076a0ad429685750bf20f3c1e483cd05ce173c17e82f90922011c4a886930a5e01ec07c80ef050608a405c82050f6d09f62a7873a80f72544136828b0ae6160413e87190626252c3388697001217ec03d868e8d2714bc349828b04b60a440f4469381de15c421a45f9845e15d44a885f907a61f6c4ca82830ae61c6418989a88bf303d41178951064e1d44141827f07de03642d8c3b3062625da2bac011062a15d22cbc5870d251026373873e86d30f3c02342058e761c6c12087710e061bc438d807d040a0da214cc0e301ca07ba148c299053610d2140c11900a509fe2be869284fb16044a6420b8686003207ac22f01ea0e8c4c680fd04160f4c4c485770095082e17280130d9a003207ac5b1045e0c9c481840905f60bf417c89ab07920f541b783d30fb60aec140827d04161f6c07a8992841703d4294820a81eb016402b80f512a62302105c59704fe06f414885730c9200242788313093a0ecc0e6820b11f602dc1a38673055515ce0ba85f9001509fe4a8893a84fb1f6c1e983c9092611fc29a827d09de13b4434827f0ae521a6373872e84fb22cc46080f511fe09f42b9c6e710d103d607c80f4850308bc20489ab05760f4c1b782f9064e240c2b98283050226cc27a89ae927722cc46089a88ae714bc3ed8573127526563a9854f0e5d24ee460871912a20e9c145893b132926ce45989af905e153c43449ab8e1e0b940088574934f15fc48240f581ea265603b805088130c9c16988f9059a0f541d98011081116c6296822f0b6203f41d1898d0a660a522d8c22f064e240c2d882fb0a660e1c07c899392a20a522d8c32705a623e41ea836b0b6125a612d81ea91ff0a442cc86a7837a25a2330c591120916c61c388fb076515d61d980d9081303d4064422f932a1984353844712a216c41608997058e0b242ba822f067601544d4848708ee0d6c27c84ad02ee011c29b84090a7a104447f8372845f15d44a887ef121a0eb402a8177045e12b40cf851112a7116c27c45758aea243434ac1770ae612b22d8c6a712a219844ca869501fa0cec2d8848d057a19222d8c69501fa1a9c4a88953132a26742558343001a16c44d446958d4e25442238661132a249c3f783ab1326015418783490d29254e2ba89a691e714040f746a78cc21a9c2b3825704b208bc47980468d4f26bc35389970cc226ac4a8833b132a254c15d89b18c5e152c337495391f2254c1d849af932e19844d5895104f6102c36349ad84e61ed24d5c9970cc2265449387ef121a0eac0bb88f9134e12b4029805513461a524d3c9950cc21fbc493827b0d011a9e33089950e1e262c48e83ab0d4e12ac2bb8343001a00ec02a86491347124c24084f88d4f06f43df80528cc31a9c4d182c1132a265c4a886610d9a269c14a85291353002432449a79346265c3538995058215d4330c951075a1984064806b01ae159c2a7866e8b63121c2d849a38d4e25444ca89a301fa1b34006899f091a03f4004800d0c91268e3538951132a249c4cf848d13261924330c6610011267e4ce899f05951a9e4a889950d4e265c4d289a700121afc1a18987134622924d3c951132a1a9c4cb89a7052a26a415d80550a521a524d4c8f907620324020895c934f265435389970aea2692452c8a5095526961d583ad11f2261c4d1c2fb06e526863dc854b0f6d1a9e387898b131a1a9c36683aa8d4f1c3c35383b0933f01144ae433b80120cec48e4921853624824cec31b055e0b2a2e3c2d70b8d086610c81ea86430be41908358933704ec0cf46a7801a002435382d0930f01cc4c3499985f20c84169499781fa264a0bcc179023126561c58951001603f44a8800b132703d41d649918dce1cea4c7c6af0aa61cf24c6c1bd0955262e07e80f5075d262635786e70e79261e06a80c886f30cec1bc485d8f0a1ebc42e876487170c4c1c5497d92fa1e124c2c68b0acd236e10d88da9307086c0f449818f4a1adc37087ad0e0a1cac055871c92ff1eec3c183f90f3509ce37286bb0e0e1e9c3d7871f04e61cb24bec79d0eca1dd43d783bf10e525ee18d889092f30304070823a8813030429383ad081225de004869492eb011c18787e292e712b426087d912e314044a740f383720a4a03ac0f300ea02924b3c00b12cd25be1908327086d099613284d70ac5230e1e988c292db1f8c3ec88a487330d5c1cc416385e200b40b1496b8bae00ca00dc08d0035) (ReplayFast.packedGroup 6 0xc6e13e814f0fb610342058003074a0e8c48984750642003213ec31b0536053c193827d079a0f4c244833b090109f618d829b029e0c9c19d827d091211dc240c2d309020a2a23bc27d029e1f6c23b829b00061f341bc8177031e062c20880f1090b0a541538545054111de0a783a50006124213ec33b029e0e8c03d836b04f90cee18d829b029e0e8c23b833b0909124648981ca86770a6c23b831b029e0e8c24e431b8536148c293814f0536121c193849305a60f241e987db04160e8c00187bf0f9a0de4289851102ee063c20880f106350a6e14d814f07461f341bc836b001a103419d89908917144c2b1433b881a05dc34289a086370a9c14a429b829e0c9c00183a51082072a13ec401080a00320d6c249042e08d40d682a2829f053c157823191d20e2c0bdc36b0019053e13e81cb0536122c3f783ab075a243406282310332148c18d820b0626072c19d814f02f50cee18d820b0626014c19d84ac891709f4245829b039612442788003039608bc18d83a90e1e23e443782fb06e6038448b44f18006072c13e822f091a12444ce831b075208f443781770a7a245c07085d28537072c00185670536170c486433b89f2268c23b88f8853709f429180030396190c28b891d136109f60e5800309e20a6c00181cb09e20cec13e80030396145c278433b91220ea4445429b89220c6c24883a9111608f40bb817d008e0384324829b0675145e1d48236892312441d844f1839624340bb83ad018a0eac1898003046a1fbc0cc86490fce20ec005447f818a08f21b6c2570acd09f648e8648829f05e40a7800a82e705cc08c423384661c12117c1cb000608bc13e832706de1f6c280864b11e509f61b6853d045e0dcc04484f103960db428b80030a5e09f4291852708fe1ac2278c22f06da0e3c4808089011e000c29181cb0a2e209429888f909e114c61618501008e21ac4d84517888e0b2429f885286db072c117853105f60db429988f90a2d085612482148a67111c16488f28a6308bc1b980890c9211fe0e5822f00060dcc047897b08fd14be04782c308ff1404172c5c3008d08be0e5800308fe0b9411782e688ff072c001847f0a5e2474412852309e114be0e5800308fe145e48e88910c9113c644889b0895f031420283ae82f305e400544a19122015424b449d8802125e255836b09f1124611884b0845f111c1628501045d11fe18d870f0a02111c117c235046e23cc0bb83ec8397072c17c847f045e122e29b85608913016c35940f781ee0dca242c6b509550be60e5847f05f214dc461447f88ea262223dc5690ea911e61b5838b110d0be60e5848d08ee121c23a82e705f111d629181ca84ff07bc0f4821d0125072e4c881cb045209fc3a8443f8f5a1e0c3d9879b111a1d8a1ffc3ff07550e1e2b4872e8503145c154417b82f60a021a3c8c90e9d0be64ce82cb133e12ac258836b0086003c1c3805909f10bd635a83aa851b0c4c20083aa850312b4343828109f10a1615182a7043e0d1a0e5c229045e072c14288e9061e23e42b3868b05f60be42b0828d0b3a101448783ac851b08a4117828511d21c3c47c82fb11ea1584187840d0ada0a32142c229050a09843a84285845208bc0e582f509360a141618561134a26142b7859c850b08bc14242f5845208bc27882f5134a14c42958410870f03240bd8343075d0dae25581b709610d7e417854b12cd0c8627b84ae8187030c02842fd8a9e1eda17ac4f105ca0b443878045096223a40bd895c859f04bc0f442cd880a100400541cb83962642163c17b09590a6e07d8076852f13b43634295931e1d5207bc3ab01ee0ec2142c2d10e1e010c02283ab07621af4007895c839713ac0e5832705ca1f6c16682f9134e1d420e5c4eb00061f1414282f9052a15fc2bc89050a3a10340e584ad0016060214ac285092e0be417d84eb095612b4187870f06e60a342b7851d035a251a146c3ad134a0fb403988c100a10a1627588a485071e0c3d6884d0ec503de07b8986800f02ec34f8007016d09f647c82cd064e0eaa119c11f0e3908be1e982e480f70f24172400380f602cc00141db842e07aa001c00300f608bc193820b03b6111c23b83490fb6148c01341db845e0c9c001820b00f6240c16882cd0fb60be42408027050e09ec14481da8417121c24982cc800701ec00180b3855e12c44a887bf04660ecc07e820a814305dc258400380f608bc19380030fb602cc05081fb04fa11ec013427d845e000c0598327014207ec03d82cd090a009c3ed42058a961d4a0fdc48b092e0b32050c0a1045e000c3ed807b040a0b1c0fd84a0840b08bc03d80030fb6028424e81fb82ee24ca050c22f00061f6c03d80a1088e07ec12581d10c4507ee117800307a601ec0508475058e0f2405987db0506166413e82050a6607ec167829284fb016c19086a6814308bc00180b30fb60dbc141807b064e240c166847f04fa09dc13c82750496074414280a10a690a160bb8573133502863ed824b11e608540c6823b074a02841c3427d845e0c9c166847f05f2240c05980030fb60f4c1e4828300f6166435381fb040b14d4142817709620c4c36341fb8a660a4c07c80fd070d02ce1178003079201ec193828704f60a240fd82c7016611ec245835f0a5a0b8c0ed40b3800607ec16380b30a561282059c22f000601ec05987da83f7)) (q (ReplayFast.packedGroup 6 0x37c0e5810f00b224ac35ec4c30a411ace0a28380885304fc31986b302d104f60e9816b02da04543d1813d0556066c45142a983a605ac0b6811502aa06ec0dc851f08520aa2359c11b0fe51ac63cd854b0f3903560cc8046812701cc06a80928cdb19b4258459d88ca16722a1c32b0a851a9e35380e501be0aaa353c7d907de150e191852084bb09742a1469f8f5a152c3d7428392fe0a0a34ac2d7069a1b52349c1ff0bc50a3e1e6828e809b1c7c3b2804d0e0d19ae27087410e8a1d244af882a84cb160c1328685115505c62918988807b1a3437087b30f4a1d8c3c1803d00bb1ecc27087ba807301740b880391251170e2e186f28cc70cac26e459d823e01f43fc4301896e1672119c7a50f7608cc18045c787920e3c1b844b9856e1d9201ec2b71056171c31f84bb097200f221fc54b0ea906263cd87830f661b8435b868d0ec60adc16b834d0b9a10fc36a83f707f618042ff86330fee1fcc21d882b0312238a2bfc0090afd001e046821d072a001a140c8330c7d03e62c78493092a0094111810d073602e421a807101f20a0232cc10d073602e403880f905490d9e15b81eb03d201e408d8820807b20141b1803d06cd115e1e9828e81a3136422b403d81a200f206bc8e5075a066406b80468c9b15f432c464b86820cf415980548c93072c1d54623839602f41d5462186261a62308c3130d49183607780f9017117e610989688b9f0c3c3f042a1839a0a822e1c773109e1c722d8c2890416014226bc68509ae207a298c3130a611676120860c8b331f640c7457f801600342e44287850e1f9c0294231862a08c213ec04104f906863e8865109ca11540d084fe8af305dc2b987cd0c5d15de33d83d90cf215922bac31906ba0cdc255457382ee248a2b7c3d70f8e158a2b6c6650ad51516063805488af0f5c2b0445381162402180c4e1087a18c431987f70c9a114c18084fc838b133401c81c508ae12c419e84f88a7f0304456849c8a671c5413345318d32122a1e3c86d0e590b3e1678046807b00f431083c68a5f12d4013452d87960d4c21645178a961e0a260c4c10a190d1609c8117093d067e0cf89670c5e05f4491432d836a08da185c30b065a14141a2416f82de08d2289c3d31059083e006820e854f21bc13b82a687070b5c1c1448184ea1222163c3550901067e0c7800b09de0b1a0bac12302ea067a288c3150d31143618788908a0f082c4a4800889e30c540c781fb019113ae2a1804689d303041d9449f893a0c3c258449d92e2011a23ac35508e9126e303856489232244321830f10dd122e3ed890c891321bc23b415980120562242c50108ef08dc11a80c108ed1206260801108e90b960a184e908a9081e12d8275040e0b9223bc177008d11d6260830f07960cb222dc1cb1219111e342890c8007117c15a888500050da60c6892c81d703ac069c0d3021d0cee342856684fb023c13e431d8496258a18dc7db07590a160cc8027050a2392186c825026a1a1217dc315056612ac1a0849685f322440bf8119062612b40dd84f884fb1f6c1bb422f875a0eac060830d008d082e06387ef122608dc1d987db0396039418e83ee83f713bc30841cb87960da20c7c31309da12aa0bdc1990fb5053e02289068277066413540c9801a03141d94011800607ec0e5845b0f7d000e00185230021000e09d8003029e0c9c168820b0d0a00443e6818f0ac615f43a840118276000c387814f064e0b440bd820b07660f64008822f0192016424b813b00061c3c0a7832705a2082c34287cd031e122a117c13b00061c3c0a7820b01421a12105c20b0a4608ba105c20b045108be0a783270276000c168817b11e20f3c38783b300220b4c17d89990416032402c80eb086a144c24b40038006148c0a7832702f604ec0fd82f9055e000c13e80110766036411742958a7a14dc283400383f60be415e813b029e0ed415a845f00060f3418d852d052a1ec43d587710ec21e043cc82d7069a19aa190c8010ea9000e0fd82f9055e004409d817b029e0c9c00183b301b2032402383ef01d60c6c3e6818f03161d442c082a6863707ec17c82af02f60ecc008814f01b2032402c849703f60be4157817b076600440a780d9019203ac09d8327008e111c001850d0f7e1f34288818f054e1d42105c13b029e0c9c001831b04160fba18dc3cf050a011a14dc50104fd07ee0a78327000607ec023820b818221020fdc14f00060a1209dc13b0a4605ec0a781fb07aa082c0e58011055e0ecc117c0c900b2125a105c14f00060a6a0fdc13b090e124c47c817b0766053c193820b07a61f6c00187bf0f9a0dac05084ed0a22063c00680eb090904ee0a78327000611d409d849b057608ba09dc13b03f60a5627587be845f072c11787da8277053c001813b08ea126c15d833a850b0c84050422f81420e9c420413b829e0f4c3ed813b03f60abc050829483f7053c001833a8277053c23a83c90fb605ec001813b055e0aec1d9849f03a21f34289818f050904ee23a814f0fb60c9c00181cb045e07ec43781770c8604ec18d4475829e000c160833b83960a6e14d87db09620c861d3891286370744437819e853705dc3ed427d890e124c169417b82f6149c14d423990de08e20bdc27d081a102c0a783a3064e0c6c190817b05a10c860a78327053609f418d840d08160e8c223817b0691) (ReplayFast.packedGroup 6 0xdfc1388049002e07042db40a38002165c4bf87bb02ea123c0518815098e09340608477047609b4253856b076219941da80e301be21ec30c85c30de20a0a051c44b0262044c437804708ee21140608279105e0c4c1bc83b2813f0afc05984848003148c000409982fe02144b984ed0016031411d84c10a0102060638059010202640f38923019e061a04cc0c700ee028c28340818102027c03b408589de05f44b94001800202141328288810b148c04c8175000202140bf814305f204640ae852902a606e40dd87de82bb05d44c1825104a60c640ae867c828705d40008099010a050c0bf812502520d1424e8663063e1f540aec6b51219050e0bf800f04aa22a446d823b018219ec13f8027068902160ba80010a52050c0d381e503d207bc10e8093047608dc0bb817d0526057402c8051132e13e4042822d8b9e011a0f2c50104a20c3c0ae89b1018e068c1d98379092d069e0ba81a702720da40cd8199004e08d20d3c175043604bc0ae89b1018e068c24f818706f2104424b80cf061e14020d1c4dd0cc61f4a0c3c0c7121a082c1d9822d061e13aa0aec31502ba13743318329124e23a440d841082bb0c5423c82fb06d60a2c478414384aa14cc0a1853b03d1050e0a181390336009c46e4143825e1a1441284cb0a7d050626888088133148c04c411d923a18ba04cc00102ea02641444113898e0c3c1b5849708f20a2c18483b3018e1282080c48f0b8103a6246887481cf1cac2a5872c81a3131c24e4099898a0c34011c44f0022112a000c0010e89007e233801e80031d340ba800100460e6426f84cf098a026425584ad133a05dc0bf867e804700040ba83990e92133c011874f0eaa0fe404c874108ce225204cc4c5004612344698449058a0a143e3833a80ff148c3aa40178b6616dc00b811d02b90196060823c8073121c47740238af6136c00ec0d10f8d0006385874b0e86135c2b783990aae05d4115874d0e8a1d543a486770d421b243a7834708c20fe401186f9023e0004314864f0cca0dfc2b580390976007403f83c10c9a106430980cd03c9007608f83f911260b6416d85b90b7e16dc2fb8247003a1f041728143034e18fc32381130bba235c2cf401d81d2039c46a861b0c3e1f4400e89248073118403184fd09fe18c431c81a3038220c42d688d50c9a03a4032400188c20fe444982d905b618d443d86190c8210f423785950c9a235417281410b761f0404c800080471d143a684d70e9e11843a187490ade1d541a383f911260b6416d85750d9219dc1cc855702ea08ac0ab80230c52193c332837f0ad600e4375807d0202061c27f84bb0b7e17dc1238103118d061e0d181870b4904061e081010831061e2308121087a061c31d81e58bca0792011c6c90cee186432088d5103a008c46341c5893200d41ce81c5056100e624c80f1007115be1cc81750af613de2bb840d8ade1582144c43f0ea50a1e144840c802b0a1c0638014881b03144458057081a16c4064c31501910a1e27b817d050e0c5425944d782ea0e642c184d70d890e661cc875289d30c4c27485988f330e5c24685488e07152c39541af873601c20b4c58f072e0d5c2a4883f121104ce099870302da05a40d7815480cf1cb438386f5078e0514101809700cd1e064be87b48a3712d428d4733844212642a44193872e123439b415f897a0e5c2c784930a920d5c39985210896002c0c9815f026d089e2a48529044d1dc61cb88bc8ec30e5c1ab85090e7300dc484413d844204f4284473783561522399c58f09260d5c41c4675839219d2398c5910442074c45b841101fa2262036c51f00da146a390c223073a169a387c84f0de90f1e1e386f483870024006870e81e30e7401a8499066a104407d80f103851c6e004800d0016187238cc103119a1f72387c00b0d1d1b8e1da882c899f160c24384ce8ceb125428d466b879e20520e2c30512820c1a0bac0d70e7607140ba464d80fe0f041b241c58a9e07143db459590b210f42dc88bb00fe0d9221ec4bb024210f22afc55f0edd04161008104827b165409e457588c219aa29fc53f008d141e0638506884b010422d407b884a01ea0d0c461034103e607c84268abf157c33a455d894e25122adc591128500fe0bf803e835b09dc0d642e588ca0b92229c7eb113d0e461c88452850f13dc143438787a60dc218cc19d106907162a9864d0f71063e10f86e282eb035c3a84171897a063a06bc0d702e21c441c340d78a4605c43888754807300e4262844908960b14098868501ad00e6112839d0a5200d4360871105620f5c1ec86850aba156c0e281750aea00e4183870f09610ac61ce83ab06320ac234ac7750f6a1e9c3c287af0f3a1a543b247158a4222d41ac44cf81a2133c2a047098a961e12381c12d100d0a7e14f816a8b5301f410085a88de30e7445742f78b2214240e982f70a411a0e1cd86828b83086c2e046e9873608742a440d38866034c1d746d5897a1124225899d11d51a0e11285488213163c1cb83570a9210d421686cd0212072c34185d503261482030c4e500c119b61b5866c855b163c1cb8549055a1b32213c5930736220203dc42700f60c1a03ac3ab075a1c3c03a8397006a070c21583068733148c21f42b18e1e0bfc158833900550ab62c78357073210b405887f500f70c14156807a8d9b163c1ab8435085a)))) (q (q (q (ReplayFast.packedGroup 6 0x64404082348353000401e81a904da03142c784950d0614a42c483ad0c46073c0bb86bd0476108c11f8549036606ae0d5871e83671c0c0d7c54b0f061dcc38e85a90de506a62c4811881d706c428f403f807a000401f8405080203ac36341538eea1e14396871f02061bd2075c4bd03f5034e21980eb075900fe000803d007e034a099c50104a60d540d440d38b1e00e425e899d09e20b9c1658355085a0e6c069403f8002162401c80c902322674173898a807b035c000803f080210140998593007a107c1e583cd03960d7c0e382a6807b000401f81330b260fc420a83a1111e054c01e41a7884e088c086839b00e2123c012419f844604340d74153800204cc2c9811310de054c37682170da206b409a81d703d6011c06d82aa82a704cc01f811310de00042028401002e12244ce83a904ee08ec005817702a505762c982230cb104ce000803f07e210541d08133079a067c01ec851007a152c0ae419f800204cc0e5803f079e0e8c0c3c177102a12c2099c133000200fc1f884150742050c428803d040a05763d787850eca1ed43d3884d09ce20320a1c58509ed04ce0008289003b161400e8564822300c40b640b5844604341cd80b4807f050c0008111026605741d680c5007d05761d0841510a200f41e581cb10de061c13c827706be21440138611096a137c2a5815c830f072c2b98643030d04ce00081430b26044c0c489270596028c189835b086610b4085853d0266011a051c9270fde128405183ae8313044c1e781cb102a05dc01380a1074e08e20a1c0010222050c2948189007e0f2c0e58177033e0064149802702821574352419f88ee210418c83a7096100fe3f783ab051a24340c3800b007e21140cc82f8831314a40a18001022200040c4829312a2132422d4189822600041058477090a0624340888b0182205409d834883130c5449381cb063202820c3c9b1062a249c1e582d30d4a1a6c32582e082bb1ebc3c28765127e1e9a0a9c4a70cfd050e00080c5075a0f2c0e588410283009c0bb8319047504ce226819b089100f63d687a50ebe00f43d6411981920314105888b00a1032602b8059019104462c283cd10c6103444782590f8e0c940a38433085a12bc1cd810e820b256c38f40f58b0e157c44740f1865a08ea074c5210a3206cc0ea40b38ee61e943b182b71301027e247821b02650006293800081030674135401788f2028c1d840018a46005c3c280010e22145a033c7090f05005e291801680530da411a40178002005c2c5869f0002005c2c5885100ce00040ba80170102085c12486ed0b16026401480b3013e04e4261854b0af102ce3d2809d0ec500a610b824903d61bb43908093047600a41b4409d88c60d9a033c5230002005c2c580670d3d00a62c5859103a6125411087310d4e13a448683ad008a0104261824b018a07ec29082ab00520d6436f811080cf005c000858b10a205d42d180170a520204000858b02ea08ac04e83bf013e02cc03383f90e3e1c1c396811f08ca07fc02685e30e421bd2033c3bf1096027c07487210a96019a074c54b0ec9027e2c5859103a6125411087310d4e249c274890d075a130c12580c50a96067a04ec5910e3a1e94346897f013e1c843b18283056e118c30b8981112a18cc0e9849509be146c21d40178a460004388869f0a52020400080170e222144358821702ea09240f580790dda046c04e83bf06ca183c3f480b3102e07f2059c54b0f4d027600080170e220204428821702ea09240f586ed0f4a1eec4bf87b30e5601742308189016602741b48705046a051413687908167024c379865b10da09b430c856c813f1b84395809f0de5005e291808100021c443588851002e0efc0ba822b0a52152c38f87af0f4e26b434886bb0dca1ed434a872d08c212dc04e86f500fa08043ee884f0b42233c1fb83fb0c1e0ae412282430342171200bc08110a21ac40ba822b0f5a1c743d2868d0f7625fc37086b70f6601742e687630a521c0c04f86f3002e0274382409f90da185c2ee8104813b03c419981c4810300040ba8597013a1bb41248217016614a42c88523035a04d40968171007212f404f80e90a9618bc040819e81d319bc040882e8167148c000809d042e05d412481eb0dda04d42cb8249022611dc02383ed04f209dc07186bf06bd02762918001013a05d429484870b2e05c401c84bd03f6112c05986d50d121c840a082bd10de248c07a81430232070c074868e8287083c0748654823312f4225811b01ce0efc2a5871f0e0e1a4c37a40f5905e19bc074c279092102ce2c8848703a60bdc4218520813b148c000859710a200042cb809d0d3d028e0608814813b02740ba80010a52165c36b854b03fa1c7c39680a30e0e051423480b302fe03a443784770476030440a80f481d3131c28640b38a961c7c294872d0e0e07fc089886f08ee09b40f985e90bda20143e888c510ba0ad424688b88147123c0008175014605fc09382f90d9e2054437894e814705d400085290a961cb436b8597022621bc23b827904ee259c0aa831301460fc41d583b301820fba051c221091e0efc3c087dd0dea03a401a829e813b00042cb879b0a521cac02e87b30d6e1b844bf87bb0d1a1c7400b80a30e09005e0ff814508d21aac22a88951126025c04e863f0c8a191c3e882db100a18b42d786670c9a) (ReplayFast.packedGroup 6 0x14a4073802f00520fc4200835f02fa208c0528235047a08fc04a80b502a6145c08180398a961bca014c001000a005c1cb85930a5a122200ec03700ca1eb43d98981056a08ca00cc3970b261234399852d10de04cc01d823501820af43448047063a0d2200bc001000a0e5c00b858f0926152400c81690dd2100436640198002001400b84930b1e14a41ab8029003a0ab4202801901d60a4a00ec4930212101400e4029800200141cb80170926163c2a4858906ae00bc00e82ad08022424014822701621dc41e583a5108100a624981610d8e13bc28f401d82e2057a00bc0170a5200740008143007200a401e850109ba01042b98166807b0f2c18784af00320a4c0da84b28073044c01484c9039612740be84a7095e0a4a00ec01d002e00e40408255051100e600b81130909007600b8001000a0e5c24c8529043615240808585003a00a401c81bd036206e40da8165096604bc18784dc80730a4c20280c5123e0504311402992a2009c14981cb080a243200ec017000a00041cb81010932086c2a48585003a1214017804507960d4c187890d051a125c1f8835f065200fc17f84df05aa152c3d787850f6a1e9c2308892803b12641cb821b0a92161410287ba802f000400280170a5200a401c801d0456050c03a401d800200741444039872e00d4112860d0526016c03d4017802e00a6000800500720a2200bc02900ae016c294801704560014000803d00ea01ee1cb8499006a1a0c1128909085601c201ec143000100a60008005007a00e4017835f08020c4c105807b1362190c4458029112101ee18980010802001401c801705ba249c34d83b503960ad405084b5087e1eb43d287b30b8618dc44d403d8a52005c11580050002050c01e80758ea601962a589ac807b000424c80350d06089403d81d900ea0b340aa4039872e16141e6856504b21f1c1a9860a802f0004002848d003a005c01e80570071005e0008005007a05f403280171046014a00bc315057a0bec335801680cb255c3f3403d8002007401e403980b605f401f81bb0072208c03240398072190a032c8b9057a014a01cc03902f100761e6801c807b00bc36384010626028c1e78187039500ee49a844c80731a24032813a805f101408c400581ae000401e858f000a00bc3768249042e07ac01d827500720264018809304760da424a80848133109c0ae8495004900e62c78217007609d413c86ed034e04d404981cb0762267401c403b8492196c152810d012500be002803d0002163c01d827904ea09dc017809d004a04940a580b309da032409e8098805f00042c78487034e00c4042802f0802026419e80ef116a134c2ea81cb02160cba017c02f038502661a884010a3e074414e81cb086500be2fd86970e361b2c361867102b2025c03e8201005e0514056403b807a0264277803d0076026601e80010b1200140698099013a009429481250166046407940ef83a21922069c03d0002001407780d2827b0d442c786610022072c117843305c6042c1858046824b03e4202819e81df0b1c24440d38002026404e85890b1e109c059811902960d44064851881671004202814a813b163c24a813d0d0600c204cc0010a52121c21380310daa02162c7822105521422002c03d016602140024081846e08d406080c706d209fa01fc17d0fbd00ee0be84ad00ca1f62014c0c101010016002803f007a00042c4858f013a00ec0598529024a143c04c82930416034c1e583cf0a0200a414d40998a0a0044287805902320b840778099058e1a6c217850100a215cc0e54125800200f400280b30a52027401d812506aa05bc149848482df1404062891f047605dc0e541258b1e04920b3c19b0535049604c82c701921404242851d09e20a4c0ea857300a103ce276814a8167000401e8589007e001429487550456152c05940d381a60e6c21640c9884a1f6204ec401080a1b1a01dc03f007a000404e852901e60a4c06480990076265c0288475039614042b940f3800200f42c7809d000a1624079812502320a5a092c8a109090276002803d000216242c78125044e14a404e8293018a0eb41d981cb0846065c35e84a9032a08ea04ec0f302321b1c1a888b5013a034a0a5c5fb02b215fc38d81c310161b0a092c005007a00042c4803f0456163c1cd85290a9202cc2a581aa81e707540c58195046902760e5831912c5001601e80010b1e12543418031013a100420286c70392001410d854902d610840dd851e800b00f400085890b1e14a424a8683013a0fc420084050d8e0724018800504da006407981b50cea22840b3819b008e030411d823f02a606bc39140058b12163c0e48495024a19d4450816f00090276000803d0b1e125434180310a52162404e8057039206a410d816b02da03cc0a5812f0416014c0e5822e835300f404e81c900ae00042c784950d0600c429481a9003203cc33a81670336116a0d4c03d013a00042c784950d0600c42c481c9092a049433a88a1026605be0608047010205ba099c8410759049602b805b036e1a1c11e823502ce030409d409d800200f42c784950d0614a42c4803f0352086c2a481b30526082c36c812f024a072c11785c90d1e18742e88133013906ce06283ad0396108c0e786bc8353000401e858f092a1a0c294858903520a4c363835101a60f3c0e581cf116a)) (q (ReplayFast.packedGroup 6 0x1dbc2c3832b12c214941f5826d04ea09ec06f82ab037e074c0e481af0f261c4c3c3872711c21e3427081410cce194400f87590a4e1b043bb87dd0ddd06be485801d07d2161c3b7832b049e258413d88e10bd606bc053801d076a0fa400785870a4a1dbc195824f12c209b413d827504420fac06f82ab03a607240e8866502821c7c293806483a321ec44b85510e3d06be00e83e90b0e1dbc195824f12c209ec0d785510de906be2f5801d07d2161c292876f0656093c4b0827b03921b0400e876f0aa206bc43841c98f1615443d740f590820c7406c80468077093c01d876f0b0e03d4265896083830e3c0e0837311b2071e0438050838b0dc41b982c311ce21bc11b41c3924e1fbc028417f82fe08ea0e0c3db12c906e62258449026a0b2402341b7811e0f7c1b94139833604e20dac2790469014e13c800c80a301440294055842620f412d82ce80a70154029800c8367047c0ff887f100611c2092c495072a14a4018812502d506c625a84b70ede1eea0d7c793076e1d9404d84b50ede0822032c78500ca1f3c1e341518a961ee208ac11502a106a610b81a78b2615220c7c4c50ac211241938540831315940c0c3e3101d059602d8292828305942b5400f8282003a0b2c55109c21e32077c37106e60ca41f6400f84aa159400780ef022f0f4c00e400f84aa15940b2800f101e010602085f481df09542b18565065605942fe81910dba011c07780e3022e172a0a0c587028206243a341418b0e15ec3aa818107a620940c781410cf5063e1e9882511ea023c33d41898b0e061e2bd85510ea9060600e81798aa21d1a0b2c2550ff901ae26288ec8017002c0ac405f876e178a006c00912ed002e33c816480131b1c2918009041e09841af40098a46149c20a814f12ce1494006800b0012152c2a885530cde017c035801707a603cc4864175892a20420b9c487105105c61cb849312210496092816c81f3149c2948427021a03e40cf80590529043e4848059066a10b421a80df021d05be2c983970e6505a618c80e5089e0c9c1578673008d02d62c883950446149c39085250a9214243c287650f5e117c243870705ae02d43d3411d846204720b3c6d3002a1b9207dc0110b8d02e607d80b882c30e3c480414d87721eea090c32103e502ce48985ef046d0276200834f085900860f88021072a1e9c17486410eaa02743da85250a121ebc37d86b90a4e0b5c3c2409d8f7600841ca87a70c6a12dc04e8371056a226c468409d8f761e9c25b846d00420ba432086350a4a1ebc40b889b02360ad4040854f0e7e08243ed809d0c5e05cc293813f10b9027634d885b0a2102061ca80b2805b158c2b284cd0db900863dc82e901921dd443d80210f3a0d8c1db801d0f25008601082e901921e9c0ee81610eaa1ebc04e847d084e00a2010c2e901921e9c31a87b5010200843ce81670f7612dc21d40218c6a1dd4301834d02d20bcc3d787f3005a18d408d811f02421c1c0a6872d0876177c43d86e50d2212d425b87bb06c60ed445d85670b6a08fc498802082d31dd443d8451002e1e4c1db836282cf09843aa41658aca133436d41618eea21ec31a84630fe6047c383801910aa1bd20afc0d7008d05762ff8831090505662b1856104ae1b6a0aac0fb029d04ce10f8035026605aa0a7c40f002a10420a5c78f0a9a1eda0a4c5930ea9050e19b83430869050613e808f00860bbc303854703d504f624680dd87261a8a05dc08f043a0e5406e80ba8277097c2c38562825f16142b1856102170f8430341098a4e1e12075c4410a061fec0c285a481931dd425c87a6802b148c064840301d60424097801502e9042608580c8802b005408440eb80b613d4075831309ea032420187d508b60ecc2888544825f0324201828e8193148c06440ef853209fa064c0c902e903ae1898621096604bc007818081a7139407740c981a603ac064813b021213d418987c30766053c060822c827713dc223857111b904ce0c78125822a0552077c14908a903ae06480eb01a617ca075c52b002d034e00a81748193049429180c90452005409940c981de034c064812e81a7148c06980eb050e08a2075c0d30a4608a400a897681a703bc06980ea826703241438008825f01641898938824b148c43b875082270b7c159410b8b021d42084c28712ed040e01f848a81e70f4c266836c81df148c2f980150e7603ac43b82fc81d7148c3a840e7839e04bc0b640d78256112a069c57d08ad004622180108193102c27a8530816b256408f82808167020c1ba40ad8632066c41340a391f212ca04cc2ef070d025631e882a810b0c8c1ae40818f6a1e9c236876480f71e1438f872d11621bd203ac0b1006d01963878774807f05dc26184ac807b03c4283403b8b0e223a014c7750eca1c7c38386f510161e9a00ec525002f148c00b40198b1e125434140178a4e001606b8001000a0e5c00b801d0b4e1c842498357042e1d84200855b0522006200ec001002e164c00283970e6600743768249042e06b40eb8799055607ac1b4810d012608ea00ec001002e164c32b8005072e14a4399822b005209e413b803b06be10041a7842d086a0a440e5810d0a92117c297801c807709dc13c8593072e165c3cc803b08020d7a01dc189124100be2c983970e66109c39c4029802e00042c98005072e1ccc07a810510a2) (ReplayFast.packedGroup 6 0x1cf42a887110e6902fe05f873d1312005435440bf84c21cba05dc331034a012205cc015023902562338094816f005417d4089802a11e2002c0150009014604480508107020c02840a5818e0142039c07300a1024624780dc811b0f7c0e0408b8a46131401e8208810f072c05b4059817e014201ec03d002a13144c4403d899220540608059011600743ed803d072205840e08087012205fa045c01502a2022a03fc6bf01e2003201ec03d102a0304264807e811713143db407f8fb60ec435f84a7047a08ec4bc80fd0ba60e140a7403d902a030401e817f01ca0eb201ec8150182204c26484c5038601fc028831901c600f202cc8150182132404584a70766132404584a5102a0304263850101e20054067800d080e016435f833f0da2081c12e8299022a085c222845d0a69022e068849e80b300541bc84c7102a1404242853f01c607ac0fc805880ff070c18983b301b2031c023830900a101ae0fa806a8037149400d801700fe1e3200dc74f07ce006a040c08b07aa0dca010c527044604340cf80b901f1006e3d9854d03fa00543c64007811a087401280bb0036149c00382c9106e03540f6401b804208741ca886701da020400d80a48157092432e81ad03ae0aaa03fc5230aa21ed2016c02d04ae19e436e856080db125411085090b22074c1c9812500b601b2034c21b072a023448a821902f607b202fc12302d900e620d888910d900a63ce87750f26017c37a402780721bd2000c5290002149c3a2800102a61d1c000802707fa01fa000c0690052054c0008493092a149c3ae87570ed21bf4392876705ae256432285bd090609843b540698052000423e876d0eba000423e852700d2000423e815302be009a034c5230f5d00a6055826101fe148c000847d0a5202ac1b08153092a04ec2c180290a4e088c42380690ede158c2b0823f076a051a014c13b0002124c07f8523092a0d84014852902a6154407440ff81fe02aa034c4d50a2a1a2c03482aa8157148c00084930e8202ac007815310921d52055c529000211f43a68001092a117c09d85570e961a8436486f90e461c2c15b814503fe047c09080aa804f149c013411f8bda1f442d585e90c661be4391814512b2047c0ff815b05d6237a013c00109261d043a2800108fa1d343918001092a054c0b48027030e0b5c4ac86ff0aaa1bda0c3c6450b7a21320b4c00108fa124c09d85830e861d043a5874d0e8a1b8c4254153800211f42c18513002d03a60748726804f160c01387d681d31e243ac86ff0e261bbc0d98768800312fc000407780ee0142000c5230b0615842b18001008a150c1f083d707ca0c8c074800f02a60596430873e82a7003c2c1856107ae2122074c5830a4e148c42385290a4a08fc1da813b01d21dbc0e9814790921c1c3d387750f5e054c2328721009903a607280e9003e09a2000c5230b0615842b180e5008e181c3e381950a4200041e68423028d057e3be83fd0f1500062c185230e2a00041f58393028f152442481aa800314942c18513000104ee2438583031d03d619580f481d7161c12f826301d6203a069c5850d0501ae03580d2823303f40a740ff897e04ea075c21704b9034e26287fd0ac20394023819902d20d22035c4cb0ac2051c193806a819b0e3c2c78736817b13b4277800c816f02f447440a7814e093c34584d90b0e24dc0a383270cda113a053c5870ff9016602c816480e31e9c3d7872d0e0e018e0ff80630bce1f92030c4ad067a12c2013c7c70b060f943624021872a087404680b680071dd41ca8427125e1e743da85250a4e04f43c28775072a1d943d782d70aae119c1a686e50d2214a439680210c9e009c1da83c50786000c1b8891506e60ad438f808301160bb430085ff0c661fdc03087a7096e034c075406186e22364164881502be18ba010c5290e5a0e543d782d708ce0d3427d86030c320bb41be82b50f261ef404083710e3e1f6c01084c9117e0bec095862e800710541da83b906e2004400187a6804f1dd411180a70eca1ebc32f8629069a13ec35d80710a4e1e14432887d083a1e4c1f883fb07ee03fc03087a70a9e1cfc245824b05421324013406188ce12dc2ac87c9019a0182038c7750a4e00943b28557072a088c314834d0f0a219443e841d0f260fc407f840909160114240807104f20462001c7af05ae0ad417686010bfe18cc418800306fa1e4a032c1af0e3e01943ba8499072623dc39b406586c200741b08527093206bc38f81870f3a1e4c42383b70eaa161c29486c100c906be24c821b001e1cfc47b85250a920e4c00b8860830f16141cb87368217099c085818882f3152c3b1414182f21d52042c0851211007e00e801f0e8e007400f8141030e0fa20a0c1af003a0ed41f4800f003e05042938529037e1d1438587230fba1baa0dfc1af003a0ed41f4801f028206fc29384950d8214943a287410e9a212c0c7874a837f06fc00f88c6837f06bc0a0801f003a0fa41da8525037e1b0429381c90e8207440ea82b706c6182440288310c4e0764426878b10ca1ea20ecc87d0efd07563bd87a110e61e7a0e4c7970ef21d6c42581c90f2906fe29381be83a3123c0c741c9891e114a0dfc1af0282007c00e83e9001e1bac3a287190e1506be00f87428283148c00f8755003a007c3a383f50e91007e00e83e9001e0ed42f58221049e))) (q (q (ReplayFast.packedGroup 6 0xdda026c2d71062215a010c52700421d52019c1bd0249007628484950442074c1ca83930221004600a80bf0f4e000c29480110f6a00741e987db07921eec3ce8033072a089429287af08c2013431a86030c82205c08d8755039a149c3c2804910ba1d9409f834d05ae058a026c015017e1e9c00887b50006007401985250f5e11841ca83d30f7612dc1e487db030614a41d081670c52193c3aa81cd02121d543d7879d0f6a000c0ab83b50d760dec0248765069a02ea024c499006a04cc02d80848067005400887b5017e1e9c00e83d30f7612dc1e4879d0fb6060c1e880030a521cb40ab83b50d221aec1d081670dea14943d784610eaa08840e685270f0a025c02487650932037438f8201012a18a4327865f0ab20134058823f02ee122405d823b04da0d2c1d3807b0b721a942f685d909be068401984fe8177105c27e850307f6139405d896a812b18d443c8653102d01261a6809505ae1394271861507f601242eb803310be193c30c8856802300742928015000600441c980698a121d52008c015017e1e9c3d7852900061f6c0e784950e5a1d942938463019201a438f80110f0a1bd40188201012e05ac09f85f110b901a624a80690062039a064c91900050316052823a817f00f400a80bf004604c43ed801d0f7102fe00187b8816f03143f640b5862a044c05b40b1848a0f142ac40ab84ee0dac1878488800f001c01140a791d2053c1d540a387920314038c405075901362a7873e802706640708046800f049c098804700b20c6a001c003000e1234009803b91ee063a009c003000e04f407840078eaa00ec00383e70f75001e00180130e3e00ec1c9804d0f6a14942a78006809b124c2c88736807701343dd84090eaa00043da852500261c7c3d38529007606c41368070809b155c07840138a4a1d54293801301d61eec357821501e1004e3c282170f4e1ebc383800300261bd4294872d0406025c0a2804d0726169c3da80eb0f76163425b80a30c62205c44d811b056a07a41b883d104b5028e3e581f6809b1e1404b8017108e1aaa001c7070a4e000c37a80b10ec900961f38754800f14a413940038e0e14a43968025000e1c7c0ff8003016a1d52008c0cf0ea9000e3aa8529004a0d8400387b507ce1eec204822b0022149429b800304e5004600985290e5a0094003871f0e0e07fc29383e7081208ac3dd879d0eca1ed41a68473072a1e1439b85250f5e09cc045814505ae013415a801105da05743c9404d86ea113c03c811b0d12078c25684590bc100963aa8527002600860128525004100963ba87850eca1e743da834d01e2029c38887a707e61e4a010c0010f76005c2c6401380261d94383804d004a149c05886f50a520082026c525017e1dd405187b500021eec2c780130f5e005c3c983bb01561c7c02687a7090e1cda026c7650e0e11ac02687748157149c05187b50b1e14a43ba80010f76005c3c983bb00261d9438387af08d61e1405582d70dea1ba424380c911061ae205fc0130eca1c1c1c6839b0dea02c629287af08d614a405540218eaa0e3c01040a38a4e14a4009876501461bd4383847311a202ae3c2872d012e0b5c35940a3802600941cd852900421d52049c2b508721d940be80a309be13cc49e87ae802705240668013092602c438f810b0eaa26241cb82170dda06b412480ab06d2076c11d81b5021a024c065800d07920272058c7550026124c13085290e5a1ed406687a70a4a1ebc38387bb060202c2009c5250f5e0e5c00981a9084e035405f871e819b0e5c2468149032603b400940bf8dea00dc396870708a202bc115800b0162124c2c780cd02e2064c3ba82d50b3a1e9a058c7bb03ba26b40a48192815f1b9c06340ad895a12c419e83168133148c4308209017e16140164013872e148c2a4801307320564097811480eb2304021c83b09f1010629181408027004c1cb85490dd2148c0d582050016043a015c099002d004e0218353072e148c009822709360a22009c03700860d3c1cb80570a4a089c2938075060600ac04580130632148c020813903de229c1ee828880eb0c641a980750116062416880ad0cc501d618c8013057a0aec0208139114e07ba021c39701f2149402b801b072e152410886e90086148c03a875301160394115820504e501d61cb8549015e10b421b807501f902be02183190301010e1cb8549008602c4216843501be011c03a8305015e0ce41a0869881630e5c2a480b1107e0e5c2a4852301fe056408ac1ab021f15a406340ff8a460e5c07f854881630e5c07e4043872e15242918043060e00dc41f80b1086e0f8407fc2050355010e02183970a920c9c4b7842d0c1602c407ec335015f0e5c29285271211015e02b80010a4603c202bc0fd072e124c2c7854906ae015c1ba80af0fe9015e2c784930a4e149407e83970a920d5c29182bb058603fc0b880af016205841de8435021e016c02b8412821f065c0a183170d7a142c0c584b081ff23f402d8341032d03f61ab858f09260e5c07cc0370a4a149c08740f1803a0822076c1a90e3d00e63c288470071017602e87ac80ff01fc06287f081d313f42818185034a1692005c5850015039623d80c681c7163c1c7854881bb01542fc80e307dd0366063873a81ab08340d340d1889606e409a812d0119033e1ca892e818f148c397873f0d5a) (ReplayFast.packedGroup 6 0xe3c2e38161002e148c00481b7001a08c40448051061e011c0948074801b148c1948047033a066c0f48217051100260048001000e14942938033051a00142e38161002e148c0018569018e028c006817d12f2004c1948047033a004423b855d037a1a92009c5250a4e00cc1468005014600340be800702c2005c29182310112254442280ab095a0c3c0598013008601ca004c001000e14942938033051a00142e381610a46000c01e80fb0592008401180d10d12004c25684f9108a043a003c5270a4a00141c785c70066001c01e80fb11b20b240b9802101a20092003c5270a4a00141c7800700321254071802f04361a72003c5270a4a00141c785c7000e020401a802b12d9001e2938525000a171c019828d11fa0e3c01b81710d3a23e40db88e9017a1f8a000c0070a4e149400280010726006c2918003040a043c2938525000a002402740078a4e149400280010726006c09e85230e22001c37380c710de00741b9802900fe239c24980ce803b149c292800500020e4c00d80070e2204f4291801d0dce031c43780b708ee09dc006831304da013400187db0142041425a854b0f5a1e940318704803b001c38885270a4a001400083930036013429180030a5200ec38680670d620fe400e87db039a01240138553018e21bc05b847704da09dc458800d10f2188433288ca803b148c38885250a4e0014000813d00760112003c5270a4a0014000839300360154003401b87a22062003c5230e2200044c485270a4a00141c982170b4e1c4409e82490dda00a40ed83690fb60dbc11d819b025202d405240018002149c2928005007a008c00d87db04620e2c053830f008e001c047812d006201640aa831a800f149c2928005000200f400d87db0716029c18782310046001c0238523026e02bc24580c10232222a00dc001007a008c291818d025606643e680c5015d0006291801b0072130c00080a1015d000600d803f017a000429180030952012c00e82048097148c0574039803600fc05e80010a4e149400285230fb623a418784a90072011c4bc8988807f006c29180af0a4e14940028103007e012c4ba80c1076201fc07080388037000429186b10a4e019c001817900360814022c9890053149c29280050a4600a4022830f0e52243404480a70d6a0cfc19487d506ee0c4403940298a46149c292848904ee09e4006861106260bd200dc52300060fe42938525000a0ed41e8801b0aa6031c102848904da15ac2a5805c803719a4316887d003500062938525000a00041e980290a720e1c47c808907621334077404d8a46000c0878523000614a4026872b00ae00242a887268013096408b800880af14a4026872b0cf61dbc391404f81e6011a026c5230a96000a01dc06d0a1208840e984ef0726049201cc37706e60e4c47c4007800e04c409381550752011c0e38076804b1a242938525015a12b401980bd004a035c043402b8a4a00ac05e403580321c8402b402b8736163c29380010a46041c0158431041200ce1e48004805710141044017802e0e3c2c2802a805f163c00b83c902c20e3c1ab8771013a036c017860a8063016403b402d849e223c07a8562804b030c038401d84f211fa008c03d047606440d1400b80061ee2004c0c100fd000e0018011001205bc3aa40098022052400580250f760024001848f0eea1d94008801d0d0614a41c686f50e5a1e1429281010f5e005c38f82d70f2601f442b87cf00dd0096001848f0075002e00487a70eea1d9400880030a4a1ebc00b8793004a12543da802d0f76002c0b2402d877612dc04d40258f4e14943d78009002e149c3c285290e5a03243ba8011000600940698208804b1d9423182d70dea00c404b8857070210a430b40218892112c164812702620234023400980120264008401d81921522004c0090f4e00f400180110792008c09381310381002600885c707920e3c21c88f9051a03dc47483ff00121e1404984b5112202e2008c525004200b43da801d0f3a000c3d785270f0a00443d3848f0116024422584490eca049c09882b505820b242338047111a071c30283730c5602fc36e8032802300840128209005a1ed43dd84b70f5e11842938785004200743ce800300220dc41b982b5087618c431c87cb0ffe22343b282bb058600e404086c1006a011c0e6859a8073000c0108529003a0dc4161875500aa01ec2a7826d038a1cfa01ac499044a020401a808300be011a016c003003a01a2014c02d009d0076292802107260e5401880030eaa088400e81d302ea01b40dd8124803b1d5401083610e020e4c3b287af05ae0e5401886f50f3a000c0ab86910dca1ed41a6846707ce1eec294872d003a1c7c04f87a7096e1c5c008802907e20e0c30a86170c360f0c1e286330ca203a440b402987560c3c02a40218006008403280f0803b1ebc37a872d06c20e241c987010eca013431285db0bfe00740148754803b1cb408d875505ae1bd4100879d03ba000c00e87b500720d3423383e705da1eec15a81e1047e090439f803300220ddc473807e80671e743c9814d10c900a6396802906c20e4c38080330ec900a639686f50402005c014403386f61ebc37a82010006088417482d7073e01342ed85ff03c6077c11f80390b22074c0368033054500e603c879d0f6a0d3423382ed05e20ad405480390022)) (q (ReplayFast.packedGroup 3 0x1400784a7000e246a00ac06102ee02840038015047100662aa80d88027154c06c400580260ec4002401787b2001200ac3a70009004e060800480230f5c002400f86260012000c0010ea10036000814b002a00342a5800a801b00043db4009802a0012003c27700a50016000878e800715f413d802c8003148c00082090a4600040018551000a0f9c3a340058002148c00185511092003c38985250f16001402687470b0e001c447876f0012007c25a878900c61bfa004c453091e01aa003c587009a148c001826d04de00b40634005800e0984002400780020102002c5230412000600080070a4a149c019828d000a) (ReplayFast.packedGroup 1 0x68001000a002c0048003003100162a88013000a000400b80110cf6011c0bb8014800b000412785670946)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  intro h32 h44 h58 h59 h60 h61 h64 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1378,Z2410,Z3653⟩,⟨Z450,Z1569,Z2681,Z3922⟩,⟨Z752,Z1847,(R Z2884 u64 64),Z4042⟩,⟨(R Z1051 u69 69),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3300,(R Z4129 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1419,Z2466,Z3749⟩,⟨Z521,Z1634,Z2698,(R Z3953 u32 32)⟩,⟨Z863,(R u70 Z1944 70),Z2911,Z4063⟩,⟨(R u7 Z1116 7),Z2276,Z3318,Z4149⟩⟩,⟨⟨(R u70 Z277 70),Z1488,(R Z2567 u58 58),Z3787⟩,⟨Z616,Z1727,(R u117 Z2782 117),Z3982⟩,⟨Z902,(R u71 Z2003 71),(R u123 Z3088 123),(R Z4090 u32 32)⟩,⟨Z1176,Z2342,Z3380,Z1176⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1522,Z2648,Z3880⟩,⟨(R u70 Z676 70),Z1795,Z2811,Z4011⟩,⟨Z994,Z2117,(R (R Z3205 u122 122) u125 125),(R Z4110 u60 60)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2369,Z3568,(R (R Z1292 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1403,Z2421,Z3707⟩,⟨Z457,Z1576,Z2685,Z3932⟩,⟨Z778,Z1879,Z2888,Z4049⟩,⟨(R u6 Z1076 6),Z2252,Z3304,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1423,Z2479,Z3760⟩,⟨Z538,Z1638,(R u117 Z2742 117),Z3960⟩,⟨Z876,(R u70 Z1950 70),(R u123 (R u121 Z3029 121) 123),(R Z4074 u60 60)⟩,⟨(R u7 Z1129 7),Z2317,Z3331,Z4154⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1508,(R (R Z2588 u113 113) u122 122),Z3823⟩,⟨(R Z627 u69 69),Z1736,(R u117 Z2786 117),(R Z3989 u32 32)⟩,⟨Z916,Z2019,(R Z3104 u122 122),(R Z4094 u32 32)⟩,⟨Z1196,Z2356,Z3410,Z1196⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1528,Z2654,Z3885⟩,⟨(R u7 Z703 7),Z1799,Z2824,Z4018⟩,⟨Z1001,(R (R Z2143 u44 44) u58 58),Z3211,Z4114⟩,⟨(R (R Z1317 u89 89) u122 122),Z2376,Z3574,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1411,Z2433,Z3713⟩,⟨Z468,Z1584,Z2689,Z3937⟩,⟨Z787,Z1889,Z2892,Z4053⟩,⟨(R u70 Z1093 70),Z2262,Z3308,Z4138⟩⟩,⟨⟨Z162,Z1462,Z2484,Z3775⟩,⟨Z570,(R u65 Z1679 65),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3968⟩,⟨Z884,(R u7 Z1978 7),(R u123 (R u121 Z3039 121) 123),Z4078⟩,⟨(R u71 Z1144 71),(R (R Z2327 u105 105) u125 125),Z3341,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 Z308 71),Z1512,Z2594,Z3829⟩,⟨(R u6 Z651 6),Z1744,Z2791,Z3996⟩,⟨Z945,Z2045,(R u61 (R u57 Z3117 57) 61),(R (R Z4099 u32 32) u60 60)⟩,⟨Z1204,Z2360,Z3486,Z1204⟩⟩,⟨⟨(R u65 Z396 65),Z1552,Z2663,Z3908⟩,⟨(R u71 Z721 71),(R Z1824 u44 44),(R u117 Z2844 117),(R Z4029 u60 60)⟩,⟨(R u117 Z1034 117),(R (R Z2164 u105 105) u122 122),(R u123 Z3244 123),(R Z4120 u60 60)⟩,⟨Z1322,Z2382,Z3579,Z1322⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1415,(R (R Z2458 u44 44) u64 64),Z3719⟩,⟨Z487,Z1619,Z2693,Z3946⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1935 70),Z2906,Z4059⟩,⟨(R u70 Z1100 70),Z2267,Z3313,(R Z4144 u60 60)⟩⟩,⟨⟨Z189,(R Z1478 u125 125),Z2541,Z3782⟩,⟨Z578,Z1710,Z2765,Z3976⟩,⟨Z894,(R u71 Z1997 71),(R u123 Z3084 123),Z4084⟩,⟨(R u71 Z1153 71),Z2332,Z3373,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),Z1517,(R Z2619 u59 59),Z3866⟩,⟨(R u70 Z668 70),Z1760,Z2796,Z4002⟩,⟨Z973,Z2059,(R (R Z3184 u58 58) u64 64),Z4104⟩,⟨Z1213,Z2365,Z3546,Z1213⟩⟩,⟨⟨Z421,Z1563,Z2676,(R Z3914 u32 32)⟩,⟨(R u71 Z729 71),Z1837,Z2857,(R Z4035 u32 32)⟩,⟨Z1041,(R Z2169 u122 122),(R Z3261 u125 125),Z4124⟩,⟨(R u123 Z1355 123),Z2388,Z3610,(R u123 Z1355 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1383,Z2411,Z3654⟩,⟨Z451,Z1570,Z2682,Z3924⟩,⟨(R Z760 u32 32),Z1849,(R Z2885 u64 64),(R Z4045 u60 60)⟩,⟨Z1057,(R (R Z2195 u44 44) u59 59),Z3301,Z4130⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1420,Z2472,Z3756⟩,⟨Z525,Z1635,(R u117 Z2729 117),(R Z3954 u32 32)⟩,⟨Z872,(R u70 Z1946 70),(R u123 (R u121 Z3026 121) 123),(R Z4064 u32 32)⟩,⟨(R u7 Z1118 7),Z2304,Z3319,(R Z4150 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),Z1499,Z2579,Z3789⟩,⟨Z619,Z1730,(R u117 Z2783 117),Z3984⟩,⟨Z905,(R u71 Z2004 71),Z3095,(R Z4091 u32 32)⟩,⟨(R Z1184 u32 32),Z2343,Z3382,(R Z1184 u32 32)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1523,Z2650,Z3881⟩,⟨(R u70 Z677 70),Z1796,Z2812,Z4012⟩,⟨Z998,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3206 u122 122) u125 125),Z4111⟩,⟨(R (R Z1293 u25 25) u58 58),Z2371,Z3569,(R (R Z1293 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1406,Z2422,Z3708⟩,⟨Z460,Z1581,Z2686,(R Z3934 u60 60)⟩,⟨Z781,Z1880,Z2889,(R Z4050 u32 32)⟩,⟨(R u70 Z1086 70),Z2253,Z3305,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1428,Z2481,Z3761⟩,⟨(R Z550 u44 44),Z1639,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3962⟩,⟨Z878,(R u70 Z1951 70),(R u123 (R u121 Z3036 121) 123),Z4075⟩,⟨(R u7 Z1130 7),(R (R Z2323 u105 105) u125 125),Z3335,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z301 71),Z1509,(R (R Z2589 u113 113) u122 122),Z3826⟩,⟨(R Z628 u69 69),Z1741,(R u117 Z2787 117),(R Z3990 u32 32)⟩,⟨Z925,Z2025,(R u61 (R u57 Z3106 57) 61),(R Z4095 u32 32)⟩,⟨Z1198,Z2357,Z3432,Z1198⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1533,Z2657,Z3902⟩,⟨(R u71 Z714 71),Z1803,(R u117 Z2834 117),(R Z4019 u32 32)⟩,⟨Z1002,Z2154,(R (R Z3236 u59 59) u64 64),Z4115⟩,⟨(R (R Z1318 u89 89) u122 122),Z2377,Z3575,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1412,Z2434,Z3715⟩,⟨Z469,Z1585,Z2690,Z3938⟩,⟨(R (R Z814 u25 25) u49 49),(R u117 Z1892 117),Z2896,Z4054⟩,⟨(R u70 Z1095 70),Z2263,Z3309,Z4139⟩⟩,⟨⟨Z163,Z1468,Z2485,Z3776⟩,⟨Z575,(R (R Z1687 u105 105) u113 113),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3972⟩,⟨Z886,(R u71 Z1988 71),(R u123 (R u121 Z3041 121) 123),Z4080⟩,⟨(R u71 Z1146 71),(R (R Z2328 u105 105) u125 125),Z3351,Z4163⟩⟩,⟨⟨(R u71 Z309 71),Z1513,(R (R Z2615 u49 49) u59 59),Z3830⟩,⟨(R u70 Z661 70),Z1745,Z2792,Z3997⟩,⟨Z949,Z2048,(R u61 (R u57 Z3118 57) 61),(R Z4100 u32 32)⟩,⟨Z1207,Z2361,Z3512,Z1207⟩⟩,⟨⟨(R u65 Z399 65),(R Z1558 u32 32),Z2666,Z3910⟩,⟨(R u71 Z723 71),(R Z1825 u44 44),(R u117 Z2845 117),Z4030⟩,⟨Z1035,(R (R Z2166 u105 105) u122 122),(R u123 Z3255 123),Z4121⟩,⟨(R (R Z1344 u25 25) u59 59),Z2383,Z3598,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1416,(R (R Z2460 u44 44) u64 64),Z3721⟩,⟨Z490,Z1620,Z2694,Z3948⟩,⟨Z845,(R u70 Z1938 70),Z2907,(R Z4060 u60 60)⟩,⟨(R u70 Z1102 70),Z2268,Z3314,Z4145⟩⟩,⟨⟨Z190,(R (R Z1479 u89 89) u125 125),(R (R Z2562 u49 49) u58 58),Z3783⟩,⟨Z579,Z1721,Z2766,Z3977⟩,⟨Z895,(R u71 Z1999 71),(R u123 Z3085 123),(R Z4087 u60 60)⟩,⟨(R u71 Z1155 71),Z2335,Z3375,Z4167⟩⟩,⟨⟨(R u71 Z313 71),Z1518,(R u123 Z2625 123),Z3868⟩,⟨(R u70 Z670 70),Z1763,Z2797,Z4004⟩,⟨Z975,Z2060,Z3198,Z4105⟩,⟨Z1214,Z2366,Z3563,Z1214⟩⟩,⟨⟨Z431,Z1564,Z2677,Z3916⟩,⟨(R u71 Z730 71),Z1839,Z2859,Z4036⟩,⟨(R u117 Z1043 117),Z2170,Z3291,Z4125⟩,⟨(R u123 Z1367 123),Z2389,Z3613,(R u123 Z1367 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1389,Z2412,Z3656⟩,⟨Z453,Z1572,Z2683,Z3926⟩,⟨Z771,Z1850,Z2886,Z4046⟩,⟨(R u6 Z1069 6),(R u123 Z2202 123),Z3302,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1421,Z2473,Z3758⟩,⟨Z526,Z1636,(R u117 Z2730 117),Z3956⟩,⟨Z873,(R u70 Z1947 70),(R u123 (R u121 Z3027 121) 123),Z4066⟩,⟨(R u7 Z1120 7),Z2306,Z3320,Z4151⟩⟩,⟨⟨(R u70 Z279 70),Z1500,Z2580,Z3791⟩,⟨Z622,Z1731,(R u117 Z2784 117),Z3986⟩,⟨Z907,Z2005,Z3096,(R Z4092 u32 32)⟩,⟨Z1190,Z2345,Z3384,Z1190⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1525,Z2651,Z3883⟩,⟨(R u70 Z679 70),Z1797,Z2813,Z4013⟩,⟨Z999,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3207 u122 122) u125 125),Z4112⟩,⟨(R (R Z1294 u25 25) u58 58),Z2372,Z3570,(R (R Z1294 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1408,Z2424,Z3710⟩,⟨Z463,Z1582,Z2687,Z3935⟩,⟨Z784,Z1883,Z2890,Z4051⟩,⟨(R u70 Z1089 70),Z2255,Z3306,Z4136⟩⟩,⟨⟨Z141,Z1456,Z2482,Z3762⟩,⟨(R Z551 u44 44),(R u65 Z1670 65),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3964⟩,⟨Z880,Z1952,(R u123 (R u121 Z3037 121) 123),Z4076⟩,⟨(R u71 Z1139 71),(R (R Z2325 u105 105) u125 125),Z3337,Z4156⟩⟩,⟨⟨(R u71 Z302 71),Z1510,(R (R Z2591 u113 113) u122 122),Z3827⟩,⟨(R u6 Z647 6),Z1742,(R u117 Z2788 117),Z3992⟩,⟨Z933,Z2028,(R u61 (R u57 Z3111 57) 61),(R Z4096 u32 32)⟩,⟨Z1200,Z2358,Z3437,Z1200⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1534,Z2659,Z3904⟩,⟨(R u71 Z717 71),(R Z1820 u44 44),(R u117 Z2835 117),Z4021⟩,⟨Z1003,Z2158,(R u123 Z3242 123),Z4117⟩,⟨(R (R Z1319 u89 89) u122 122),Z2378,Z3577,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1413,Z2435,Z3716⟩,⟨Z472,Z1586,Z2691,Z3942⟩,⟨(R u65 Z821 65),(R u117 Z1895 117),Z2898,Z4055⟩,⟨(R u70 Z1097 70),Z2265,Z3310,Z4140⟩⟩,⟨⟨Z187,(R (R Z1476 u89 89) u125 125),Z2486,Z3778⟩,⟨Z576,Z1693,Z2753,(R Z3974 u60 60)⟩,⟨Z889,(R u71 Z1993 71),(R u123 Z3050 123),Z4081⟩,⟨(R u71 Z1150 71),Z2329,Z3352,Z4164⟩⟩,⟨⟨(R u71 Z310 71),Z1514,(R (R Z2616 u49 49) u59 59),Z3854⟩,⟨(R u70 Z664 70),Z1746,Z2793,Z3998⟩,⟨Z950,Z2051,(R u61 (R u57 Z3124 57) 61),(R Z4101 u32 32)⟩,⟨Z1210,Z2362,Z3515,Z1210⟩⟩,⟨⟨(R u65 Z405 65),Z1561,Z2674,Z3912⟩,⟨(R u71 Z726 71),Z1828,(R u117 Z2846 117),Z4031⟩,⟨(R u117 Z1037 117),(R (R Z2167 u105 105) u122 122),(R u123 Z3256 123),Z4122⟩,⟨(R (R Z1345 u25 25) u59 59),Z2385,Z3602,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1417,(R (R Z2461 u44 44) u64 64),Z3722⟩,⟨Z493,Z1621,Z2695,Z3950⟩,⟨Z856,(R u70 Z1940 70),Z2909,Z4061⟩,⟨(R u70 Z1103 70),Z2269,Z3315,Z4146⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1480 u89 89) u125 125),(R (R Z2563 u49 49) u58 58),Z3784⟩,⟨Z610,Z1722,(R u117 Z2780 117),Z3978⟩,⟨Z896,(R u71 Z2000 71),(R u123 Z3086 123),Z4088⟩,⟨(R u71 Z1156 71),Z2340,Z3376,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1519,(R Z2643 u113 113),Z3875⟩,⟨(R u70 Z673 70),Z1773,Z2805,Z4008⟩,⟨Z977,Z2061,Z3200,Z4107⟩,⟨Z1269,Z2367,Z3564,Z1269⟩⟩,⟨⟨Z437,Z1565,Z2678,Z3918⟩,⟨(R u71 Z732 71),Z1841,(R Z2880 u64 64),Z4037⟩,⟨(R u117 Z1045 117),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3294,Z4126⟩,⟨Z1375,Z2394,Z3620,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1402,Z2419,Z3658⟩,⟨Z454,Z1575,Z2684,Z3928⟩,⟨Z772,Z1851,Z2887,Z4047⟩,⟨(R u6 Z1071 6),(R Z2218 u105 105),Z3303,Z4132⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1422,Z2475,Z3759⟩,⟨Z527,Z1637,(R u117 Z2736 117),Z3958⟩,⟨Z875,(R u70 Z1949 70),(R u123 (R u121 Z3028 121) 123),Z4068⟩,⟨(R u7 Z1124 7),Z2311,Z3321,Z4152⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1505 u32 32),Z2583,Z3792⟩,⟨Z625,Z1733,(R u117 Z2785 117),Z3988⟩,⟨Z913,Z2011,Z3097,(R Z4093 u32 32)⟩,⟨Z1191,Z2353,Z3386,Z1191⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1526,Z2653,Z3884⟩,⟨(R u7 Z700 7),Z1798,Z2815,Z4014⟩,⟨Z1000,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3209 u122 122) u125 125),Z4113⟩,⟨Z1312,Z2374,Z3572,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1410,Z2430,Z3712⟩,⟨Z466,Z1583,Z2688,Z3936⟩,⟨Z786,(R u117 Z1886 117),Z2891,Z4052⟩,⟨(R u70 Z1091 70),Z2261,Z3307,(R Z4137 u60 60)⟩⟩,⟨⟨Z161,Z1457,Z2483,Z3763⟩,⟨Z567,(R u65 Z1673 65),(R (R u117 Z2750 117) u125 125),Z3966⟩,⟨Z882,(R u7 Z1977 7),(R u123 (R u121 Z3038 121) 123),(R Z4077 u32 32)⟩,⟨(R u71 Z1142 71),(R Z2326 u125 125),Z3339,Z4157⟩⟩,⟨⟨(R u71 Z303 71),Z1511,(R (R Z2592 u113 113) u122 122),Z3828⟩,⟨(R u6 Z650 6),Z1743,Z2790,Z3994⟩,⟨Z937,Z2042,(R u61 (R u57 Z3112 57) 61),(R Z4098 u32 32)⟩,⟨Z1202,Z2359,Z3472,Z1202⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1547,Z2660,Z3906⟩,⟨(R u71 Z720 71),(R Z1823 u44 44),(R u117 Z2836 117),Z4023⟩,⟨Z1032,Z2161,(R u123 Z3243 123),Z4119⟩,⟨(R (R Z1320 u89 89) u122 122),Z2381,Z3578,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1414,(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z484,Z1614,Z2692,Z3944⟩,⟨(R u65 Z824 65),(R Z1900 u69 69),Z2904,Z4057⟩,⟨(R u70 Z1099 70),Z2266,Z3311,Z4141⟩⟩,⟨⟨Z188,(R (R Z1477 u89 89) u125 125),Z2487,Z3780⟩,⟨Z577,Z1707,Z2764,Z3975⟩,⟨Z892,(R u71 Z1994 71),(R u123 Z3083 123),Z4082⟩,⟨(R u71 Z1152 71),Z2330,Z3372,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z311 71),Z1516,(R (R Z2618 u49 49) u59 59),Z3861⟩,⟨(R u70 Z667 70),Z1754,Z2794,Z4000⟩,⟨Z951,Z2054,Z3158,Z4102⟩,⟨Z1212,Z2363,Z3545,Z1212⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1562,Z2675,(R Z3913 u32 32)⟩,⟨(R u71 Z727 71),Z1836,(R u117 Z2847 117),Z4034⟩,⟨(R u117 Z1039 117),(R (R Z2168 u105 105) u122 122),Z3257,Z4123⟩,⟨(R (R Z1346 u25 25) u59 59),Z2387,Z3603,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1418,Z2465,Z3724⟩,⟨Z501,Z1622,Z2697,Z3952⟩,⟨Z860,(R u70 Z1941 70),Z2910,Z4062⟩,⟨Z1105,Z2271,Z3317,Z4147⟩⟩,⟨⟨(R u70 Z273 70),Z1481,(R (R Z2565 u49 49) u58 58),Z3786⟩,⟨Z613,Z1725,(R u117 Z2781 117),Z3980⟩,⟨Z898,(R u71 Z2002 71),(R u123 Z3087 123),Z4089⟩,⟨Z1163,Z2341,Z3378,Z1163⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1520,Z2647,Z3876⟩,⟨(R u70 Z674 70),Z1775,Z2806,(R Z4010 u60 60)⟩,⟨Z988,Z2063,Z3204,Z4109⟩,⟨(R (R Z1291 u25 25) u58 58),Z2368,Z3566,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨Z440,Z1566,Z2679,Z3920⟩,⟨Z739,Z1846,(R Z2881 u64 64),Z4039⟩,⟨(R u117 Z1048 117),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3299,Z4128⟩,⟨Z1377,Z2409,Z3652,Z1377⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
