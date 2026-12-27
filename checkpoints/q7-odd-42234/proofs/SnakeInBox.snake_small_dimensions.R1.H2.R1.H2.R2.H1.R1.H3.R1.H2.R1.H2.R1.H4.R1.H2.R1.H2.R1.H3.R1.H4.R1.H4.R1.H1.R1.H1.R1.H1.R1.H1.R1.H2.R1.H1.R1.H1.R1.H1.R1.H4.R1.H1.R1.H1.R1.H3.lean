import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153058410315186360) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1187975) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977629) (lf 2072733)) (node (node (lf 1695889) (lf 3375385) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 105563317338136) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744817) (lf 1603336999258325028)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 16643981384) (lf 97318524526761) (lf 97318524526761)) (lf 1477220814650114056) (lf 129207851638955)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 4362543145) (lf 1080978823360118928) (lf 132507192058063))) (node (node (node (lf 73733) (lf 770110) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 14362402902) (lf 6912548903) (lf 6912548903)) (lf 139100906021037) (lf 14967038159)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 117659019165736) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 61029808136231)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 138552827412566) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 62129722662989)) (node (node (lf 14966579351) (lf 3375485) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 1540282755446358038) (lf 13577312605488510795824))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 10201735192) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4362592315) (lf 1777825)) (node (node (lf 12013756563) (lf 3178801) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (lf 11953832472922519257092) (lf 9076870068535266164902)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 131957099724906) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 139104127639725)) (node (node (lf 7084274890716363292816) (lf 10201636888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576115755) (lf 14564384921) (lf 9445818464107210014928))) (node (node (node (lf 1679505) (lf 3244301) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 14630920282) (lf 128104984289417) (lf 128104984289417)) (lf 105565935485086) (lf 7181459491)) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 14228652096) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 1117024664621449384)) (node (node (lf 4093878299) (lf 3359083) (lf 4093878299) (lf 4093878299)) (lf 4228325399) (lf 14027448519) (lf 7584211051)) (node (node (lf 8338730055520019054755) (lf 14630821978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844221098) (lf 14698504347) (lf 16577781975)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 11275395112) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810925) (lf 1826911)) (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 119856968712216) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728417) (lf 125909316706469)) (node (node (lf 963857191810515078) (lf 3227975) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132503030849705) (lf 15302557796) (lf 132503030849705) (lf 132503030849705)) (lf 50032947060803) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 6107586627) (lf 1080995317913796814))) (node (node (node (lf 1122437) (lf 17249050873) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 15301927012) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472885) (lf 1004422578034032798)) (node (node (lf 3422724115) (lf 3309863) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 128654135607336) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 1612349146650951718)) (node (node (lf 119309428007061) (lf 3359063) (lf 119309428007061) (lf 119309428007061)) (node (lf 417811) (lf 131956025983066) (lf 417811) (lf 417811)) (lf 1053962173398221003) (lf 68726792429645)) (node (node (lf 35736342749209) (lf 3473789) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 135804653084887) (lf 141303419363565))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 532543) (lf 14564335777)) (node (node (lf 29138736029715) (lf 3375413) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 105565599039546) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 128108608659625)) (node (node (lf 120407194837147) (lf 3309923) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995733) (lf 138554572243056) (lf 103915996995733) (lf 103915996995733)) (lf 15906480325) (lf 139104396091597)) (node (node (lf 6644080675) (lf 12080685108) (lf 6644080675) (lf 6644080675)) (lf 11584825526706189451290) (lf 136903762026649) (lf 9445818464106941382832))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 15436226662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96716463925156082222497824) (lf 15369789635)) (node (node (lf 7822230220957885309060) (lf 3522875) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 61030211084331)) (node (node (lf 10478020867438799962132) (lf 3342701) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 3422871575) (lf 14966972615) (lf 7584210991)) (node (node (lf 55528894275619) (lf 15436128358) (lf 55528894275619) (lf 55528894275619)) (lf 855786745484361882) (lf 1794253) (lf 25233924152)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 12483354682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 95509714816837451367415836) (lf 6376087631)) (node (node (lf 1187857) (lf 3490077) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 131951596797976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 1062977070778040516)) (node (node (lf 18143619768329) (lf 3424585) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 16644735096) (lf 132504104607917) (lf 132504104607917)) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 6375858207) (lf 3408249) (lf 6375858207) (lf 6375858207)) (lf 66524816023605) (lf 119311307415701) (lf 1076488969238724782))) (node (node (node (lf 1105927) (lf 17249050817) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 15704580202) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139100905971869) (lf 1826977)) (node (node (lf 3422773267) (lf 3457321) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 102266661453876) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 131407277777095)) (node (node (lf 7969822186296669536392) (lf 3490135) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824099) (lf 128658162139236) (lf 12550824099) (lf 12550824099)) (lf 7315497035) (lf 132507057873125)) (node (node (lf 10805829789) (lf 57349) (lf 10805829789) (lf 10805829789)) (lf 136902151184537) (lf 1108007568621101206) (lf 132507191877809))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 12886089792) (lf 128104984289447) (lf 128104984289447)) (lf 4228341807) (lf 6913040483)) (node (node (lf 10182836931262867980292) (lf 3506485) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 1026937276964839556) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 6376005711) (lf 9298240007368016167116)) (node (node (lf 87650737709102135901454371) (lf 12885991488) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559963) (lf 52232909905995) (lf 679987))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 16107315312) (lf 58827831877675) (lf 58827831877675)) (lf 11806208974138999439392) (lf 15504007331)) (node (node (lf 47830836387863) (lf 3309885) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 138551351017536) (lf 35737416605737) (lf 35737416605737)) (lf 1035941177349128326) (lf 13355938164705535475786)) (node (node (lf 1286299) (lf 3342703) (lf 1286299) (lf 1286299)) (lf 1396146674166186006) (lf 1712209) (lf 7449960527)) (node (node (lf 55528894341157) (lf 16107217008) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026781) (lf 16980336853) (lf 141303956300009)))) (node (node (node (node (lf 1597587) (lf 140754468831420) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 1105992) (lf 2751782947) (lf 2751782947)) (lf 139101174472891) (lf 12913148743045081579550)) (node (node (lf 663569) (lf 3359011) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 102265856147496) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 10330428900450345598984) (lf 3162443) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827497320592) (lf 126458199326806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206375243971) (lf 59930565189677)) (node (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (lf 35737953443865) (lf 52232641470535) (lf 62129856716849))) (node (node (node (lf 581639) (lf 17248952513) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401632412) (lf 14966988961)) (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 9076870068535266394310)) (node (node (lf 32437673631771) (lf 3440987) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286629) (lf 128658296356966) (lf 33538930286629) (lf 33538930286629)) (lf 14027432139) (lf 139104127639781)) (node (node (lf 106113677893785) (lf 1187845) (lf 106113677893785) (lf 106113677893785)) (lf 1116994424494424216) (lf 14564384981) (lf 132507057660081))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 1736849) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405487) (lf 7181492323)) (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 131953878499386) (lf 12819243183) (lf 12819243183)) (lf 47834058006599) (lf 1117024664621465828)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 15235063971) (lf 1736837) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 1558297154224209946) (lf 1859763))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 16912621692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 59930162520101)) (node (node (lf 84023517438318590189256710) (lf 3440961) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91880723694654925561987088) (lf 15301640264) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 131407546245291)) (node (node (lf 12684861589) (lf 3457393) (lf 12684861589) (lf 12684861589)) (lf 4362543157) (lf 12396716465226540220432) (lf 110620845065368920025317422)) (node (node (lf 95119098552483) (lf 16912523388) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860085) (lf 1745101) (lf 141303956185305))))) (node (node (node (node (node (lf 548869) (lf 1153058410315055288) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 10200743943) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311925) (lf 16980287693)) (node (node (lf 1302663) (lf 3424537) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 10201137176) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744801) (lf 1603340847750348836)) (node (node (lf 711652314142883974) (lf 3227973) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783085) (lf 16912449608) (lf 106114751783085) (lf 106114751783085)) (lf 1477224663142154248) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 3391859) (lf 2214846487) (lf 2214846487)) (lf 4362543129) (lf 6107619411) (lf 132507192058031))) (node (node (node (lf 172037) (lf 7382745150) (lf 172037) (lf 172037)) (node (lf 6912532515) (lf 14630469639) (lf 6912532515) (lf 6912532515)) (lf 139100906021021) (lf 14967038111)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 119858042454056) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 1612349146651181126)) (node (node (lf 88520954912905) (lf 3211601) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 125358956118106) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 62129722662957)) (node (node (lf 14966841503) (lf 3391869) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 1540278906820018198) (lf 1657386792661942320))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 11274616849) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4362592315) (lf 2105553)) (node (node (lf 801725406134829203) (lf 3211569) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (lf 11953940561512599404548) (lf 9076870067985174806694)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 136355146301546) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712333) (lf 139104396091621)) (node (node (lf 1335331) (lf 11274616837) (lf 1335331) (lf 1335331)) (lf 34638576115739) (lf 136903762043033) (lf 9445818464107210014896))) (node (node (node (lf 1286277) (lf 3260685) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 15301640209) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015844126878) (lf 106993846205060452603936802)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 1925227)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (lf 3825524759) (lf 16040730831) (lf 7584211047)) (node (node (lf 1351717) (lf 15301640197) (lf 1351717) (lf 1351717)) (lf 855787295844221082) (lf 122610245001371) (lf 136356019618006)))) (node (node (node (node (lf 1204357) (lf 25502392428) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 12080021511) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 52232909938767)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 125354526933016) (lf 129205167022243) (lf 129205167022243)) (lf 141300197630113) (lf 130307766132933)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 15436775526) (lf 132504104607919) (lf 132504104607919)) (lf 58829979623499) (lf 1071985919098699946)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 8120639513) (lf 6107586579) (lf 1080995317913796782))) (node (node (node (lf 1220741) (lf 141304224751809) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472877) (lf 1827033)) (node (node (lf 5570207763) (lf 3375401) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 131952670539816) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3408215) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 1053962173263995074) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 3506557) (lf 35736342732825) (lf 35736342732825)) (lf 136901614280857) (lf 122609976533143) (lf 141303419363561))) (node (node (node (lf 756683911430455428) (lf 3293443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 4362592303) (lf 17248755873)) (node (node (lf 29139004465171) (lf 3391797) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 12482838586) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 136905372803303)) (node (node (lf 102814874558611) (lf 3375461) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 138555109113976) (lf 99517816152213) (lf 99517816152213)) (lf 1941709) (lf 139104396091565)) (node (node (lf 2886000675) (lf 12482723845) (lf 2886000675) (lf 2886000675)) (lf 11584834533905444192282) (lf 16711884953) (lf 9445818463007429755056))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 15704342545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 15369789603)) (node (node (lf 1237015) (lf 3178813) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 59930565173323)) (node (node (lf 10805813403) (lf 3162479) (lf 10805813403) (lf 10805813403)) (lf 4228177943) (lf 16040714439) (lf 7449960551)) (node (node (lf 29140078370853) (lf 15704342533) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 2072795) (lf 25233924152)))) (node (node (node (node (lf 1335431) (lf 17249050861) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 12885426183) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187765) (lf 6376087583)) (node (node (lf 139273) (lf 3178785) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 1062977070778040484)) (node (node (lf 18143619751945) (lf 3457353) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607913) (lf 16913170556) (lf 132504104607913) (lf 132504104607913)) (lf 12175328513094859710530) (lf 62129722712141)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 14295802005) (lf 1974385))) (node (node (node (lf 73735) (lf 17249018097) (lf 73735) (lf 73735)) (node (lf 1035923583082487942) (lf 16107044871) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7084401006900703232156) (lf 14967054545)) (node (node (lf 5570256915) (lf 3506473) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 105565196386356) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 131407277777063)) (node (node (lf 7969822190145161576584) (lf 3539287) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824083) (lf 131956697071716) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 139104396091627)) (node (node (lf 106113677910169) (lf 1105925) (lf 106113677910169) (lf 106113677910169)) (lf 136901614182553) (lf 1108004270018969750) (lf 141303419347177))) (node (node (node (lf 237573) (lf 3482023) (lf 237573) (lf 237573)) (node (lf 128105521160359) (lf 589841) (lf 128105521160359) (lf 128105521160359)) (lf 4228341791) (lf 7181475939)) (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 7449747535) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 589829) (lf 11208532131) (lf 11208532131)) (lf 103916399648939) (lf 52232909905947) (lf 203416228479026))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 16643981329) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421881) (lf 15772442819)) (node (node (lf 5838675991) (lf 3350935) (lf 5838675991) (lf 5838675991)) (node (lf 62125695672361) (lf 1736776) (lf 62125695672361) (lf 62125695672361)) (lf 1035945575395639430) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 3375473) (lf 10805813397) (lf 10805813397)) (lf 1396149973103722518) (lf 62127843434569) (lf 7449960495)) (node (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311931) (lf 14698586269) (lf 141303956299961)))) (node (node (node (node (lf 1597603) (lf 7449862207) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 1736711) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 14967070935)) (node (node (lf 1187977) (lf 3391779) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 105564391079976) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 1892455)) (node (node (lf 10330428900450345582600) (lf 3195211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466419) (lf 128657222615126) (lf 1466419) (lf 1466419)) (lf 129207314784459) (lf 68726792478797)) (node (node (lf 12819095707) (lf 3539321) (lf 12819095707) (lf 12819095707)) (lf 66524816023593) (lf 52232641470487) (lf 1657386792662171728))) (node (node (node (lf 1122439) (lf 1157563659344281792) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 16912449543) (lf 26940786663433) (lf 26940786663433)) (lf 9298010295745849426076) (lf 17248805025)) (node (node (lf 12013707411) (lf 3244331) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 9076870068535266394278)) (node (node (lf 50029725442067) (lf 3490139) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661720085) (lf 131956831289446) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 130307900350669)) (node (node (lf 10805813401) (lf 1089553) (lf 10805813401) (lf 10805813401)) (lf 1116998273120665752) (lf 136903762043093) (lf 141303419314385))) (node (node (node (lf 9887797121271134814212) (lf 3178761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 14362001425) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405471) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3473719) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 1080992019110461608)) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (lf 846776247694688404) (lf 7449731143) (lf 9298240007367613317292)) (node (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 1558295504352788506) (lf 16510632114))) (node (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 92369177608216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691389089) (lf 59930162274341)) (node (node (lf 87421443301523) (lf 3473729) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 15435874376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1477224663142154308) (lf 130307900137643)) (node (node (lf 1286293) (lf 3482023) (lf 1286293) (lf 1286293)) (lf 3825639465) (lf 14027448525) (lf 132507192090855)) (node (node (lf 99517145063587) (lf 139271) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860077) (lf 2072789) (lf 141303956185273))))) (node (node (node (node (node (lf 286739) (lf 1121531562716496056) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 10201653272) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311917) (lf 16980287645)) (node (node (lf 1433735) (lf 3490073) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 14228324376) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171377) (lf 128108474425541)) (node (node (lf 963853893275631750) (lf 3342661) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030849709) (lf 14363033686) (lf 132503030849709) (lf 132503030849709)) (lf 1477224663142137864) (lf 1071986469458690218)) (node (node (lf 4228128799) (lf 3424627) (lf 4228128799) (lf 4228128799)) (lf 8120705081) (lf 5839151171) (lf 131407411994831))) (node (node (node (lf 303109) (lf 7382745150) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 14630838362) (lf 6912598055) (lf 6912598055)) (lf 106115557138605) (lf 122610245099727)) (node (node (lf 1543675923) (lf 3162407) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 125355600674856) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 1612349146651181094)) (node (node (lf 101715631349909) (lf 3260753) (lf 101715631349909) (lf 101715631349909)) (node (lf 483379) (lf 126458467762266) (lf 483379) (lf 483379)) (lf 981897982156300482) (lf 68727060930637)) (node (node (lf 8191210140627843104918) (lf 3416479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184565) (lf 1540282755446259734) (lf 1657386792527724592))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 11275477032) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4362592303) (lf 1712289)) (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 132506789404901)) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 138554169589866) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 132507057823949)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051498) (lf 16711885013) (lf 8892402629997261095088))) (node (node (node (lf 1417349) (lf 3293453) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 15302008932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 15504023779)) (node (node (lf 7822122132367603810436) (lf 3440955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (lf 98531217821735768159698950) (lf 61030211084387)) (node (node (lf 4093911069) (lf 3441003) (lf 4093911069) (lf 4093911069)) (lf 4228276263) (lf 13893198023) (lf 62129856897071)) (node (node (lf 29139809902627) (lf 15301910628) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844155546) (lf 122060489179290) (lf 2039929)))) (node (node (node (node (lf 1335429) (lf 208915598770236) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 12080701492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95507501207548606221221916) (lf 6376087639)) (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 126454038577176) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 15705210986) (lf 106114751766697) (lf 106114751766697)) (lf 58829979639883) (lf 1941613)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 35737953542185) (lf 14564368581) (lf 1080995317913600174))) (node (node (node (lf 1351813) (lf 17249050865) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472861) (lf 1827025)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 136350717116456) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 128108608643271)) (node (node (lf 7969714099905612644488) (lf 3424599) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 10625473221738958618640) (lf 3539325) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115288604825) (lf 1108007568621101254) (lf 132507192074449))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 12483436602) (lf 128104447402149) (lf 128104447402149)) (lf 4362592287) (lf 1153043564894748832)) (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 14228602938) (lf 7449468971) (lf 7449468971)) (lf 954875284410613892) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3391845) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447589) (lf 1695823) (lf 139104127590605)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 105016045559987) (lf 1117012018962530456) (lf 811091))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 15704662122) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 15772475619)) (node (node (lf 1677910035) (lf 3244349) (lf 1677910035) (lf 1677910035)) (node (lf 35737416622121) (lf 131954281152576) (lf 35737416622121) (lf 35737416622121)) (lf 127008023109831) (lf 61030076801099)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 1396149973103820838) (lf 16040845519) (lf 61030076833871)) (node (node (lf 55528357437477) (lf 15704563818) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026805) (lf 1794205) (lf 25233924152)))) (node (node (node (node (lf 1597575) (lf 17249050813) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 12886007872) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187757) (lf 6376054863)) (node (node (lf 270353) (lf 3211553) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 138548666662936) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 1044961022799544484)) (node (node (lf 10330428900450345598996) (lf 3490121) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7084346957107568115856) (lf 119861129461846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 68726792478821)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 118761551593620) (lf 62129856946257))) (node (node (node (lf 188423) (lf 141303956250817) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 16107233392) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9298023808194401697964) (lf 14967054497)) (node (node (lf 82814444134824463330082835) (lf 3522857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 12080185396) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 128108608413863)) (node (node (lf 7969822190145161560200) (lf 3359067) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 837768498751226002) (lf 136354743648356) (lf 837768498751226002) (lf 837768498751226002)) (lf 7315529805) (lf 132507057873101)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 864792845361676440) (lf 9076798002144061472918) (lf 132507057856721))) (node (node (node (lf 630789) (lf 3514795) (lf 630789) (lf 630789)) (node (lf 101716705222821) (lf 1187912) (lf 101716705222821) (lf 101716705222821)) (lf 516143) (lf 6778806339)) (node (node (lf 117108257235091) (lf 3359031) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 47833655337027) (lf 136904835899561)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 6375989323) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 1089608) (lf 11476967587) (lf 11476967587)) (lf 103916399648923) (lf 1558297154224275530) (lf 2023651))) (node (node (node (lf 385031) (lf 3522835) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 16644186232) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421873) (lf 15772442787)) (node (node (lf 5838659603) (lf 3375425) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446957) (lf 14362001480) (lf 62126769446957) (lf 62126769446957)) (lf 1035945575865442438) (lf 13355929156955920744490)) (node (node (lf 12684894365) (lf 3408241) (lf 12684894365) (lf 12684894365)) (lf 1396149972701069334) (lf 62127843418185) (lf 7449927759)) (node (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 33539064504365) (lf 16980336845) (lf 136905775456473)))) (node (node (node (node (lf 873787397950718084) (lf 901214) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 1736839) (lf 3154452519) (lf 3154452519)) (lf 103916399665309) (lf 14967070927)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 11274879016) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 61029808365607)) (node (node (lf 101715094462613) (lf 3293515) (lf 101715094462613) (lf 101715094462613)) (node (lf 434227) (lf 131955757547606) (lf 434227) (lf 434227)) (lf 120410416439491) (lf 68726792478765)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 66524816023577) (lf 52232641372183) (lf 1657386792662171696))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 89462576903014139050622984) (lf 16912539772) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808193998979228) (lf 1777873)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 8781695141208057757862)) (node (node (lf 50031738724379) (lf 3162463) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 136354877866086) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679563) (lf 130307900350637)) (node (node (lf 12953329821) (lf 1187973) (lf 12953329821) (lf 12953329821)) (lf 1531963) (lf 119311441764505) (lf 141303419314353))) (node (node (node (lf 1286289) (lf 3178765) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 14362484822) (lf 128104447385737) (lf 128104447385737)) (lf 105565935583406) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3506487) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 1117020816129425576)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 7449862223) (lf 1957999)) (node (node (lf 12013854883) (lf 14362386518) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 12765570287405265141786) (lf 16712130791))) (node (node (node (lf 1302673) (lf 3277077) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 98966247473176) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 1603340847750594628)) (node (node (lf 118207768879251) (lf 3522881) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 15704342600) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12101424440460528091144) (lf 131407411962027)) (node (node (lf 1548445) (lf 3506545) (lf 1548445) (lf 1548445)) (lf 3825639449) (lf 16174948559) (lf 132507192090831)) (node (node (lf 125905424130211) (lf 1187847) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860061) (lf 1745053) (lf 136904835801273))))) (node (node (node (node (node (lf 548883) (lf 1153058409375531192) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 11274616839) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311901) (lf 1135026967093543068)) (node (node (lf 1695879) (lf 3522841) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 117657945423896) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 130307497681093)) (node (node (lf 963857191877664902) (lf 3162439) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106114751783081) (lf 14631469146) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 3473779) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 5839151123) (lf 131407411994799))) (node (node (node (lf 565253) (lf 141304224751857) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138589) (lf 122610245099679)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 126455112319016) (lf 7315365933) (lf 7315365933)) (lf 5570650179) (lf 1612345298024710182)) (node (node (lf 119307280490633) (lf 3342673) (lf 119307280490633) (lf 119307280490633)) (node (lf 417827) (lf 128657491050586) (lf 417827) (lf 417827)) (lf 1053955576194228418) (lf 68727060930605)) (node (node (lf 1318945) (lf 3441021) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 12617996332616565440534) (lf 132507192107241))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218129416) (lf 12080021521) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 4362592287) (lf 2105505)) (node (node (lf 15944596496403) (lf 3309873) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 136904835916005)) (node (node (lf 102815008792731) (lf 3228003) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (lf 1679557) (lf 132507057823917)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051482) (lf 14564368537) (lf 9445818464107209818288))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 15435874321) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356162593) (lf 15772459235)) (node (node (lf 7822230220957683957892) (lf 3506491) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 61030211084363)) (node (node (lf 4093878293) (lf 3457387) (lf 4093878293) (lf 4093878293)) (lf 4228276247) (lf 16040714443) (lf 7584211023)) (node (node (lf 55528088969251) (lf 15435874309) (lf 55528088969251) (lf 55528088969251)) (lf 846779546229620890) (lf 1794261) (lf 3080313)))) (node (node (node (node (lf 1597573) (lf 25502392380) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714830349899919622172) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 128653061865496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 130307497435301)) (node (node (lf 13745439023113) (lf 3408201) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 16107864176) (lf 132503030833321) (lf 132503030833321)) (lf 58829979607107) (lf 62129722712165)) (node (node (lf 6375596055) (lf 3375481) (lf 6375596055) (lf 6375596055)) (lf 35737953542169) (lf 14564368533) (lf 1080995317645164718))) (node (node (node (lf 1613957) (lf 141304224686273) (lf 1613957) (lf 1613957)) (node (lf 783718705347707014) (lf 15704342535) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100905971885) (lf 2105567)) (node (node (lf 5570224147) (lf 3424553) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (lf 15235326147) (lf 135805726957799)) (node (node (lf 7969822190145161576596) (lf 3473751) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170899) (lf 126459138850916) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 110016824881924623630434348)) (node (node (lf 10625612834976808796176) (lf 3383707) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 136902151184553) (lf 999917878962077846) (lf 132507192074417))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (node (lf 101716705222823) (lf 12885426193) (lf 101716705222823) (lf 101716705222823)) (lf 516155) (lf 1859683)) (node (node (lf 10182728842672787832836) (lf 3473717) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 1026932878448541828) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 5436465223) (lf 139104127590573)) (node (node (lf 6644097059) (lf 12885426181) (lf 6644097059) (lf 6644097059)) (lf 105016045559979) (lf 1794139) (lf 811059))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 16107044881) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 15504007363)) (node (node (lf 2080579607) (lf 3277117) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (lf 963883583311200390) (lf 61030076801067)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 1396149973103820822) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 55528894308389) (lf 16107044869) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026797) (lf 14698586317) (lf 25233924152)))) (node (node (node (node (lf 1335443) (lf 16980484285) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 589831) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 6376054815)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 98967321215016) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 1062975421309026468)) (node (node (lf 10330428896601853558792) (lf 3539273) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855234388183685070992) (lf 125358687682646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509478091) (lf 59930565189709)) (node (node (lf 12819112095) (lf 3473785) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 1761367) (lf 62129856946225))) (node (node (node (lf 319495) (lf 17249018049) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 9298023808194401697948) (lf 17248805073)) (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 14228553780) (lf 12684992677) (lf 12684992677)) (lf 1017924579749298371) (lf 131407143297191)) (node (node (lf 1269787) (lf 3391835) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 132507057873069)) (node (node (lf 12953329823) (lf 139269) (lf 12953329823) (lf 12953329823)) (lf 1116998273120764072) (lf 1108007568553853078) (lf 132507057856689))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 1736721) (lf 97318121808009) (lf 97318121808009)) (lf 516127) (lf 6778806307)) (node (node (lf 99516339626131) (lf 3408183) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 128655343566906) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 7449731147) (lf 9298240007368015970476)) (node (node (lf 12013838499) (lf 1736709) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 1558297154224275482) (lf 2023603))) (node (node (node (lf 647175) (lf 3178773) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 16912449553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744829) (lf 1876069)) (node (node (lf 5838725143) (lf 3408193) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446953) (lf 14630469704) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453701) (lf 131407546245323)) (node (node (lf 1319069) (lf 3441009) (lf 1319069) (lf 1319069)) (lf 1515577) (lf 12396576851988690042896) (lf 7449927727)) (node (node (lf 88255274414894044026257412) (lf 16912449541) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 33539064504349) (lf 16980336797) (lf 136905775456441)))) (node (node (node (node (lf 1089541) (lf 901182) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 14362001415) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 14967070879)) (node (node (lf 1450129) (lf 3195173) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 14228455464) (lf 4094042157) (lf 4094042157)) (lf 5570601027) (lf 56631493189671)) (node (node (lf 101715631349911) (lf 3342667) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 136353804124246) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 68727060930661)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 66524279021593) (lf 1540282755446358086) (lf 13577312605488510795824))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 10200743953) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1564735) (lf 2105561)) (node (node (lf 12013723795) (lf 3309867) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 9076843046387410583718)) (node (node (lf 50031738740763) (lf 3277151) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 138553901154406) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 139104127639757)) (node (node (lf 12953329817) (lf 10200743941) (lf 12953329817) (lf 12953329817)) (lf 34638710399019) (lf 16711885015) (lf 132506789224625))) (node (node (node (lf 1417361) (lf 3195149) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 14630469649) (lf 128105521225897) (lf 128105521225897)) (lf 105565935583390) (lf 7181459523)) (node (node (lf 117110136316053) (lf 3522871) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 12885491776) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 1117024664621465768)) (node (node (lf 1946378261) (lf 3539303) (lf 1946378261) (lf 1946378261)) (lf 4228325415) (lf 14027448523) (lf 62129856929895)) (node (node (lf 12013887651) (lf 14630469637) (lf 12013887651) (lf 12013887651)) (lf 7010609527555859234970) (lf 14967070923) (lf 16712130775))) (node (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 1603340847750594596)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494649641645356941328) (lf 16107044936) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12101424440460528091144) (lf 131407411765419)) (node (node (lf 1302559) (lf 3539313) (lf 1302559) (lf 1302559)) (lf 8120639541) (lf 16174948557) (lf 132507192090799)) (node (node (lf 99517413499043) (lf 1105937) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977645) (lf 2072781) (lf 1153058410315186392))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241e33387da8007000c5ec89f3072e21260128023063a301a27ec2090da6199c3988692847b154464c4055874231a2001c9c709fa000a029c3a11845000e010802317b227cc1c580eb01de30ac4e78c950236069c02a8053136e009c00189b10fd6265c42988b1122608f440f88210aba06bc4498897107e21244348907124a328460b84e519a508f60128021087e0dac22789cb0826124c24882eb074208f2615c38b13b630ac3f089e70892276c02a89b7004e00843f58c17132e21a4429883f1226248440f88210ec61dd4304857913ae16e466b85ae927b267449e4c2b93b6112461544fd99aa13f242ac32b08260d5227ec02100462f644f9838b0fd6266442a88850236265c4298913139e03bc02989b7004e26c40d78839112627bc41f88691942207c40e845500f615642a884fc994326dc4d88ca099b30e84189848c99af134c27e4cd597b203bc4ed80eb19aa27dc41689ef0892207c3b189e70fc230aa66ac9db19aa16e44eb48739286213603d884d10e5335601089f307161fac4cb88531226202423289db00aa26dc013883b08921e4c40f8821185618242ae87e10b5e279c2698c1710d220fc4908cd38af213f25ecc0f317b133461fc83c6999325544d7890c922b274c01380211166215448a88210b3a140261ec7d90e0930ee0aa85e497b3276c5ec8c3b0b7e0ddc3ef880298770e0c6634bd993b616fc66489db01d630ec4e78c3d06d61f7c0138025004216cc40189d309a60ebc4e18bd90485333e3048ccd88922082665c4ab09e133266638c3b889230ea663c837139d331618e83409877275c4ed87df01d630ea661cca9196d33060aa83e8997f1d1403648b590ae22d265ec775103932ee4ca88ae997332cc4074cb7804e00945f44cb58e8a1f2a644c749191132ce5ad88cc99631d8c657c6510d4532b632886a697fb2ff44f34cab8ca21d8c3524ca9991622b2653c777103d13f627e89d2994b1d8c40e4ca385c6023a650c7670ed201ea64fc6cb0ffd327630887711049326e64888f69933154c40e4c97874a200a64ac88510aa324e4cc87ea992326944654c8f8c3616c2646c7df0b7e200a645c9a5129932263a5806c990f2dbc4554c858236320e4cc8c81928a221263fc7df176931f63b586aa91eb23544d788f498f721444c94889933a222263cc993132a23e263bc6cb0dae279c11089c298eb068c2304c739042157440f4c7186560f8a445c99f111531be01280210442091c4f382f70d9627ba636c43f104131ae3b3881c98d30c4c24a423d847a270a633c60d10413186012802308060d144658c61119931963b4881e98c72e443534c61909e214447b89a7103e11ac3cb880c98bf265c5c886a498bb132c0364c5b87e6203a62cc8531161315e3e988c9135e260262ac6250a421792629c74f00d931463678c4f875e2002626c6091039312e4c88c49934a268a623c84f1346203a622c7df0b7e310e41b87fe988316ec4024c3f8b76200a61ec7df13ae30ee6138bb49873235442c88ab048530de1d28800986b0094011831d06820db45b788c8986725343528c31909e255a617c6090b6130b65e5824297cb2f944584c17936e26c4410881f0aba305a615c9d70b7230a62d88c278c122082612c36d17c72f8c46a4c238626125a610c75d0d75307e2dc85b0983b2e6419e4c1b87da0f1260cc5230bc9305e3bb807a91a7215c4694c15875e304e189826a98231f7c607c5bf178d30363048824981726443f54c09885601b2603c7ed132226944658340980b20ac4014c039052200a5fcc83517f130061d4880497ff2e2c4674bfd90662fe25fdc6590ed61a8a5fcc9ef17ef1d8c40f4bf5977a263a5f9cb9b0fd92fc63d18bef93262fb64ca897697d7136c3514be98ca21a025f3c91317cb25ec4cb4be390b22f225f0c98d114d238642c88e097bf167c2ad881c97bb0c7c5edc02500460d025e5cbcb11612f662808bd511652f5e36387fe97ab215448a4bd38e7220625e8c75d103d2f3e1d28835100124264c68908979b19643e9460b8b06182c270859e9797214c4cb87ec9793263c3f64b998fda2e644654bc790661ffa45ec88f12da22f25e2c31f07f20cf25e1c65b0b0a1f4a5e0c31d06f608841a086a7177f23245dec9af12a92eee3eb859506ae05f42a3806c9773194433f4bb78e4a1c9c02d4bb58b7616c25d9c6950d2615243a3806c97631a54349854909992e8e2b58ba2975f194c38786f2975b1e040474bab8ef61c2a5d4c7dd0fb52e9e32987150de12e964d7896097470b9c0474ba18ce200725cfc53f055e01b25cec9af11552e6e4a68b99934a26425cbc0f701ea2e3a5cac36d0d4a2e4e46d8b9192f6256a5c7c223044a2d8e5b18008971b078c34b4b8b90a625425c4c0f306dd2e1e110836c970b19b43ed4b838bea01b25c0c331066600725bfc7050e160aec29f806c96fb21ac5bdc05b1087210c42f4b7984560ba25bbc75f0d4920f641e800896eb19cc291870896e7002402d883d133a21725b8c98f16df26bc46a4b6d8e821cfc0364b6b8656104c1f14b69889e207a5b3c71f16cb100c406451d8a3a12da5b1c07b1082267c4354b6190862d7e435807a96bb202c5adc851134d2d664c089af131d2d5e25784ad0e052d5606c859496a707ec1ac4b5181be16525a7c3850fd52d361bf83851565) (q (ReplayFast.packedGroup 6 0x1f1a6e1c76b10393706227882080fb01f450080df01b2040a6dfc711101536f647b846c91fb00640aa88fc9b7703ac1b74db9813a026c1d585c91b4136de2c18d6299a7334c4d14db58e1a1a4a6d9c3f9101d36b607580c29b0708841b84b9d8fa6090c5ce89808c53360c52c808100fa179c3144d8394b218bc6c18dad14ea30fe3ef8c3e9b5b18bc6ce8a7914b218246d18dac9b0718bc6ce8a7914b218241bb8d831b5a29d2427c0a1013e1fa44c8884f13462074405875d0e1a1f1a6d8c7e91b5f1c7c5ae4dad813e02744108ccd087e29442498da987d6347a6c1c7df0b761ffc6d48d8314c936a66668da914a20e945244dab977a26826c1c6d10d8e360c5384da9863a0ddc04f809d1042333421f8a5109260ebc1f58a45101e07bc6d3c9ad11a60cf26d2c9af12e5368e04e809b06ee0dfc1c58a49148216f46d0c0df0269367e5ae87e89b3b17ec52c4d9b863a0cf26ccc1370bad365e38688189b2b03146c74d9381b20d6a6c8c3b701be0eea6c7c4b90b2936360f78bb89987330c46a46fd8dfa0fa26c5c5c312293626104826c9b0f0e145284d8587c629326c1cca514d1360611086a4986308843e986a51862260a6bfc99511b135f64ca89589af7113c41246ed926a26042ea87d3103a141c32786ed0eba1c0c5364d798ec61d846bbca6914da19b43814d75888620826b9c931128a23726b8c92b134a260a5d0ca01137a19bc5d04d6f87d6203a6b6c1ef068935ae17b82449ad30e7c3f64d679932263a6b2c2f70f39358e07985a09ac30fac19e4d5f8752200266fccdf0cfd35763f78b9b0cfd2d663e98b590fd9356e3b08d598886207a6abc761103935566668a5091fb149c2f2485790ae23f2699cd3314e9354e5ad8d3c9aa30c746a7c44906d935363b08d229a970c941b74b5b96b6253a6a4c4bf0cf9351e2c2883c9a8b03cc6a1c44106dd34a66948a589a8308843534d3f8d96209c4004d3d8e2a203269dc3250fa52fb65f688829a73194c387867c9a6f06ac06681149083267c4204b7d96fa01ea69ac0f306e134ce2e28a589a630c741b74d2f8ed6274a696c0cd067d21664aa8859131e1f9a695c76b0d4934a62dc8a5c9a4f0e4418f83ed0679349642e805a9a4710fc40f4d2188060e4468fcd17101d2d765ae899296c32d8442f4d1d872e1faa68dc81f107f10fc1f0483d907e20f268cc4dd0b3d345e4d3885190a2264c3f54d159016336e66d89a29a27100c4074d118cfa25be5ae894e923301ec3bc8871128225ba21bc99d123110d621b80670869343e4178d0d0c063022686c8190c0a322265ac57f1969342e05f81029a1315142a086909a0f1e0c11686ba9a0b17fc6298d03903230263008c08996f13b465b4d018a9601b4300875899ff151c2664cfd8f061f2267dccf519f31d3c5c14cf78cca1a5267ac81908562e0a679c043023533c60ca819f09252e0e2fb8b8292c320444d0885912c2260437885d10fa533be1d681bf026533b6214835699d716f42d94ce98c12339a5d6c7831759339e3ae881c99cb037c2e3812e99c705dc6444ce187221faa66fcb9b0fcd3376186826c99b7213c66bc9910fcd335663d87e6998f25ec4894cb78f021ae2650c2170d85318631d8132986b213c4f189e7129a32da5fec9eb0e2a278a5fcc2b700d92eee3ae89d38892207a4e1c64f042e1aea4a8c81906ae05ec5b649158756200a429c3ab10010d8e4f9885312a20ddc48a8bf90fbe1f744ed89e706c62eec4e3837b13861b544e989e29777000c4df85cb17752fe600189bf0b960ddc401491586ee000c48a89be92a3214c4f98bfd12a21f744f3836106f22fe44e74c2b85ba08d24a8c951186a273c41a89ef06f630ac4e14c35871a270c36a86cf0dae278c4f389ef196e253c42889a716ce20a44fb495186ee25425fec9f3138e30d43f88bfd198d274e4e9865109ba32dc63b86a6986b27cc66389f310a60ddc4a8838113861b5c61589ee92a3000c4df85cb1009214e4f98c6110a522be42c89550d4d214e45789c7000626fc0128023186a335c3ee89e7063a0d0446588cf109e214c456895119aa201c65b89e30daa32844e14cd7800626fc45789c7186a31be2e58802986b009401183b10766273c4e1831d0682232c42788ad18de33543ff87dd13ce08842248c3499ab17244eb4c6f804a00846374c6193e622bc4e38837105220cc4e789f713de11246304cd3934a22b2661c9af1295328601280211985308e4ca892c915f000c4df83ab115e273c6118ca11776325a661c2210485328600185cb137d32664d789289847331c457c8af000626fc1d585cb10062eee5dd89d6922b172c40348af915e2ff40128021089220cc61189ef13860bdc48a824697fb000c4df83ab0892172c40287dd17f931be637824297771f5c4dc801f01be2eec1ab82b706b122be4ed87df000626fc1d585c3100622bc6634c3385ee091a457c9db0fbe000c4df83ab0b86200c457880498571b543678c2b13c6279c1b586510ec630cc65b4c77977a252a60bcc1713cd30ae3678bf713cd22be2248003137e170c07589b913660094010801f1846270c61589ef05ee091c457885111f211bc02581a7026530ae012802118ee1b2c368824313ce330c4f14c238d9e2ff2001c0f30005305e65b89e297b30824369869293631964492c4dd0d45) (ReplayFast.packedGroup 6 0x19542604e1b864a113c1e34bb580d2019c3aa445f833e068c5da445d88be022422e4e1989ba1f9c6b385a49c2f115c70ac6171041384e27785610ad61f12708c6050c0601b2707c5ff0c0201b2706c7e917ea1a9a705c35906aa05e40724e0995ae0fcc5754bb1976200bc34a4e0787023816192844106d9380e36b8d5e9c03260c3e94b958cb22e526ffc1fd0d25328e01f8ca29bfb00ac01785949bf71b4434c4df583de37d46c64df9833e16da6b8c6510ca62ce269dcd3b1ae2358a6fbc99d10d137d65ff833c9be712b42934c778d4631dc33e4df18fa635c42cf496b933a25aa6f7c31f067937ae522859e9bc71c544054dbb85ee1e926dcc2210d51368e07985a29b3b1e6c6c4c84f12e935e62ce8502929f26544a74d778eba2da2441c995110535562248b849a2b20d40484c9f906a325a5d0c7010bc92e1618e8d1306f229c253cc71f196236ac4054911932a244253ac6590ed63602538c9a71afe0dba536c0d906ad237e47f88de80bb01742f38a5894d3113c1b740c18182055a532c7e1003213ac08185b694bb1d743824a51875a1232427c9a51bd50206691848c80fb040c6858061817a0f8a02fcb810fb5017631480a1013a01740308a61109e017c303864d105a37744188815102629c453a8a511bc62974224881f010201843b1807d14d214943f086ec80bf17ec02f4a5589ba29362cf86a3148b2e444974335866a1f6a4fecdbb0b610f0e6ef88fa81231f7464f407d8eba35e202fc07d14ca213c53086290142027453c864d01220ddc1e18a710e3e202c4d3899512b227f453a883700be294452e87df0b5a20142698cb114d21b3c5228399071a29046dc8a4893fb01f4532884f0c52028404e864d01220f0c5388a7913731c7c68a48b18c1a169a1e1c839106629441c28a74812318a4050884f013a19345308a7900fa024452e805f14ea1fa44c889a51346202c407870d07d60f0a02fc58314f2299402f8061106629c43ad871f0c1a202c4d089af126a175440e8d570a0e1d743b18d76812318a4050884f013a01843268a7900fa29944de8a01012229d441988370fbe2ed45388a510b5a1c7c269880b134e268c4ca89a512b223dc6588a6909d622c42678a4d0b2a110c1f980b7103e11ac5d0801d0eba0bdc52286cf11b308a435d48b18fbe26f4500806109d6133c5c08595016e2e843ed43618ec2274a048c629109e01f45328a79014202743268a6113fa02444dc87e91b62264453889a51072268c5288d131016203c62d8a490e561ca438a8407149a016c536832b10ba26742248869103e20842ae861300f61ddc534807f8fc22e1203ec84f1b3a0174030860714f20d8431480a1013a193404f807f137a020446c8a751b1229a403e8a491b461fa44c889a51346344c405880f14a21c341f5883914e21e3c3b18dbf103e29b421f86670e0612342928019095a12c42ca85af023a038a03eca750c52362453c807d0faa1f5c6d187e91322265c4d2897b134622c4405880f0e1a0fac52a8a690c5235546f7859301be1a5c52081e3041229141108043048537be2ca868d06b5355653489bd1402355434886930b5e13240f182090406291400e822101fa090c0218a4080fb36242d685b11bde12ac03e85949bdf280404084f09b1329d4050809d0c9a29e43f085ad0b62134c2758a551be229246c486c50d9220ec6f78a449be31f842d684eb014202743268df1134e26544c98da30fd537c64de8a011a2636cc5288a4d10722e0453889071b7e29b26c4c7e10cca29e453a80a1013e01fc02f89bd1402362441c8a51070a1fa44c889a51346316c405880f149a1c341f5832b120e1f14349875d0406207c00e828f087e02f41ef4d8994ea027c04d883b1bde29141d08d889bdf37c404e809b00fa368c2ca81350fd212e45208997008625ec6f74df186ee0e8c3f4807d1482265c2ca804312f612e46f7c9130a012366050809d0c9a20cc41b87df176a23645284d5594020204665869091b329c46aa8a4d11b2344c6df8a4914da37b6195890691b303ac538844911b2207c1bb8763100a1b1c53448d9934e265446c844906e6207c10b875d0ec21d8c5368a690cce37a636386ba9aab03ac2218c5b134e265446c881f0eba1d843b18a6d14d2199c36386bb100a085c1bb837286c3298431480a1109e02746ce864d1bd20fac52e860d0b0629e440789a7132a24b44c9882106c229d441b8d5486c316841b087ea9bd3297431480a1109e02746ce864d14f229846f48a51106e29d43f38991078626943868deb9346202a6f4ca5d14c2379e3068ccc9bcb160c68c4de3969e0f0e30685831322263c4d289af126e0f0a6c2cd670fdd1bb627585ac87871bb42eb8821063604dc21f83c31b093786050809d0c99377e4bd89789bbb20a43264ddb8c1a355a6ecc8290ffd375e19787da9a531494384484f909e34a26eac66504121b2434a4dd3887e2fda6e8c70f1b99373e07983831ac61124699cd7306dd213e6998a610c1a213a6e6c6530cfd372e1b586a89b9321b403d4d8789ba168a427ca610b0618fc4fe80911372361c3f58991131e26944d789a3126e24a42eb881d1042167c2d082d30ab6063403d886b133e217c52c85fb14f2213c405880f14e205845db4dc78d8a1a426c3c63f06ee027c04e8821087e12546c34dc58eba))) (q (q (ReplayFast.packedGroup 6 0x2c2c03d8b0d0cda398443786c912da2c2444b871f035e3882245c92d16222bcc03083ad150a0e8455b8d1d132e25ec4bc8991134a232c4d1831d06ee119411b8a5713ae286c4188b1300be122640f845508ae210c3938487176e217442f899d133e21a4461807b05f215cc3d14487819a102c19f405f943a27643ae87630ec209845858b0d04a61f8433686c309d6017a030c92d1622119411b8a5713ae286c2438b050fce26444cb89a512f6268c4bc806110622c4c70b881f103a115430a807b10d621a44cf899d10be2304742871f176e2c2471f8e3d156d01864968b11090e2c143f38991134a232c4d1806114ae275c50d8a5913b21d743b487630ece1d845858b0d0cda20c45898e1700f621ac4cf885f09120c34405870d0e3e2edc3818b0902ba38fc0368ab70a760c741bf840b1c8a1a62244c7670ed224b458887e70ec6263c4d7892911aa26444d289a3091206fc6b7848c891308dc50e8a57143629644ec8a85009203cc1c5826b10da085c6b187d106e1121e7268061125a2c4411b8a5713ae286c4ec826109121f543eb87e1161625cc175848b090e0f8c4ac879d0e1a1c7c5848e3f0d262adc73182571c922a142e0813492b325dc4ca895913261fa440f837f06be2adc6558e3f161125ce4968b111cfa12243f08b0b0fae24b40308b11143a29644ec848d07c206fc024826d04d6393c0fe8c2a89130184496826116222bcc50e8a5713ae286c244871f161238fc55b837f0fd226444cb89a512f6268c4bc881f08aa115c6b78e7505d61e8c2b9864b80f621ac4cf885f1cf51226030892d04c22c4424482eb1d01122650e84891ce9098650e8a5913b21d743b1876116162c343f0866d0d721aec27684eb045608a4047801d0c4606dc0a8810103490186726892d16222e0403087e30d9201f63f38daf161101865c087d70faa1e4c4968b1115e6119411b8a1d14ae275c52c87e116161b643b18e3f156e0dfc3f48991132e26944bd89a312f2207c40e84550c12210c3868711161a203c1f5807d05d6122c130806080fb12341f0864b037e06dc144807d011e16bc2b585650e05210e406879b12e6102c20485751085219602d894110c92e064968b1115e6119411b8a5713ae286c5c08b050fce26444cb898f134a25ec4d789a3130625e44ad89291c2e3a0c40f881d08aa185403d8869133a2304742871f161238fc3648ab716160c741bf84dd178632fc5cb8e289d0b20343ce829f05f13a0e3f38991134a268c3b18b0b0d922c2438f880a9cff18342c1859e9c4303cc1c5811910da16942d084f90f9a19f2244c3eb091220347108d16970324b45c08b111cfe0bac245848704c201843648b090e3e3a063ce8cd599aa25da030c92d16221e4c11b8a5713ae286c4ec8b0b0db219dc71f8ab71c922a142e08cef026a01840bd80e69cff24b45888a1d1cea39f61f584891c42347a73ccc4713212e0650e8a5913b21d743b1876116162c3433683d31cea0c1c12886c309da13ac0478b811c460f8c145815100390f4e52c89d9082e2dfc1e987da9ceb123431d864b037e01f42d84e3b8e222032496c3af106e38ec4968b0f062612541d78641100d39ce32487ca8a8b1f0c2a287c892ab38fc55b492d94ae39d458289d914b20ebc41b8e73162639e43ee8b0b0ec638ec4038af309ba172c54280f3125a265440e86151436207c22a8e1700f621a44ce88c110d6267c42f89a712ee28740248465046e275c4aa8b091c7e2adc4b98e7b976e38f6205880e92e71e74406840905f124b649689591c5125563b1871f0ca232c471e895512f626bc4d489729cf30ebc41b88011c77276452c83af106e39cc5898e75160a2bcc36a86cf0dae2c245858b0f09ba32c44ab8955134a26bc4d1897392e638ea73bc31d01e60df41b88d730b4939d641b83af191939ce20c8819091e124415a854b02ee01b2738c7df0b86200a737c1bd0925210642080089cdb0be4421c05b1086230a61ecc3d07c1240e4c689029cd70b14161836c9c8f0a241f048a7891e391c136486d8c2e206c03d837306de21b4193898d114e089a734c99f1201399e20c88189ccb1c3c5864e618eba206c7304e63817205b40734e618b4a134c35e4e5f83ba076c1f04e5d851e0f8272dc0f3150939664d289a31019395e10b83709cab20645894e4986fe1fa44cb897b12b61d8c729897913222694465831d103e115c22a8e489ca7088c32e86a49ca32a141c587630fd226444cb89a512f6268c4bc8e391626106424782eb1b2e1e72727ca8507161fa44cb897b12b625e44c889a5129a2c2432887631956085c72882eb1c9e1e72728cb0904ca078c33f8e4f8e3e39364188b129c970a2c1f04e498ec61e743d18727047a01ec435899f10be227c5db81f5019a0d02723c3eb1c8b078c19e4e438fbe2012720c711161938fe10488549c7b25e44ad879d0d4a0bac10b826a9c771d8c71cc71f0f3a203417583eb091d01f60ca848900f9018619980609c6f06dc0a981a49c5338a43514e358dae2002719c6d5100138c638f880c9c5f1c7c7134da59b4a2552716c51f096d38ae2c18b069c531f342d14e278f3a2034712cc4912e9388e1f483e102de2dfa710c37706fe2adc209848c9c3f1c343d24cbf92aa235435286a90f9e16741b847538e8e32fa3a8c75100d61d4a70ec67f0d06) (ReplayFast.packedGroup 6 0x23c21f89d9179a2c447108951156e0c741bf881f087e29644ec875d0ec22c343368c51160e1fa44c789af11aa20841b6860d042e2c1471cc4ed0d85388602f843f103e017c5898b111b5e10fc3b08b0d0cda388455b831d06fe30ac3648db1161138865898b111c7e01f24a8c4191c7e254440c8855176a152c102806c92a30cac4a84c518a421c0c2fb8b6c979b36bc4bd8c50930726944c18bcc9b5f25e4585897b00be287452c845908b6023c2a6843f0afa36bc5888e211ba60eb41d08a85156e25364a6881e9bef1884326494d863a0c4c5858a5713ae286c3ae87c90f8e1fa457986d30e1a26444c78b09134a26bc328894d11aa19f4410836d06de12ec0c780ed171d374e50e8a5900be116422d808f0afa0c4c21f8dd31bee207a710c37f07162adc5428413037e014a6fbca5913b21d743b587c7049e2c326e9c417037a125a6d7c3af1c69365e399881899c7106442e8496997f2c1c2908702996f06e424b4bb78f86158c3e5497b9072017c23e8837162225ec21f8bb70d92199471f8929156e0c7440f8c2b8eba1aec10b8c24976f2c3c41b8b11161220c4589871f0fce264c4ca883116262de64d3880a9347148433687850e0525ee41c89799616017c6e98b0e92e70df45c44967836e124a4b1c97b12cd192e32587ea92b7115440f49558df21a4a496c7e1196d24a61bb837f12a9244e19e88cd932a2332480c7e10fb5232e3068b06914f081c3494885934a258a435c7dd18a121a613e82e890bf1cec381853b0d21192e72c899084c306741f140618b062c1202fc06114b2276402f8b0f0626217c4968b1104c20eb454283a1156e34744c889a5134635bc579892d162209841bb83ad150a0e8455b805f161e0c4c3258d1d103e115c4cc8945110a265c4bd895b132226944c189a300c2287452c89d90926069c0de81b710d621a4436c70d101521ae18e8a1d14ae275c50d8a5910d62c345d68b0b0cb22f3435286a3094a0dac26d8b8f01920452435c77f0efa023a434c7c70f8615fc2be825b00da023c13e82bc8c97017c587831300c229644ec864b10bf2c4c20c849310bb338c40c464b8eba017c5878313125a2c4413083ad150a0e8455b8d1d132226944d1806114b2276432583eb082e1054406806d0e1a15fc3e3464b8eba017c587831300c2287452c89d9092606f40db885d16161dac3258b0c90bb1b343e485450f8615f4036808f055e2de2325c24f0f8e30f42bf828500d9093e39a873700d9017e4968b1115e609841d68a8507422adc68e898f135e23544cb897b12f226444d288cb06ee0184232823714ae275c50d8a5913b2017c1278b130832192c58686010911192e52b8a1b1aae207c0c88d97063a1e743cd8e6b0ae601ec434899d11820be414f829d067912265b6881887a70a141f0424f9a3a265c4bd89791322269446589a3063a122202fc26100c229644ec875d0ec61d845858b0d0cda017c589841907a6097c12786bb0fae20641f1817116d90f4e20c8a5913b2124c0de8b6d0e0a0a14707405f925a2c445798261075a2a141d08ab71a3a26644a28885131e26bc49488d513222694465894d063a0ddc232848707a6017c58243d381e60dbc1b8821710b90986030892d1622287452c89d904c22c3c189848f092a0fac2098419082e10540df8ab7162601b4024831d06fe1fa42bf8991132e26944bd89a31196256c406833d114e1c340f186d30d9a1f1c1318b0916161d7410b86790d4909864968b1115e6295c4eb8a1b14b227645db8ab706fe1fa44c88997134a25ec4d1897904c20f4c175830d0f461e742b9885f103e115422b864a87a724b45888bb7156e0dfc3f48991134a268c030848f07d610644078b1284c32edc55b8a5913b20f4c186826110bf383c5894261976e2adc1e9830d060e0bac3b18b0b0ece1da44968b1106fe1fa44cc8945110a263c4d7892911aa265c4bd891312f226444d288cb1346253418e806115e608dc52b89d7143621b43ca871f0e4a2c243648261160a385c03d886b10d2267c4ce885f1202216c4b98045108521b63b18b0b0ec22c34336875d143a29644ec87a5101a0fac24881a7037a06dc0df806d011e2a1428b8c2b0e061cec58443d38ec62c2c3b08b0d0cda1d744968b1106fe1fa44c789af11aa26444d288cb00c2123c4368b050fc20f4a5dbc92d162201845798237143a29644ec84131c7e123c2488b0905d60c1c18681a7037a06dc0df808f00da2a1472887e71322265c4c78999134a25ec4d78945129a268c4bc88d5125222145db8c2b0f3a38e43868e5498572c2c2bd854d14ae286c3ae87690ec21e545868e210a2e2c1431084ed0add2f0e6fb807a976f018450e8a5913b2104c247849105d60c1c18687a30f4a2dac3ae87630ec21c340c9816b16162c34047806d0cda2e0628b870296c30abc1474973890e2eda4acc5470d2d21b618e8a1d14b22764247849507d606fc19e8a850092078c0798e5704c501860308839161d210e28185050936130a245c2d305a20db2030c92d16222bcc232823714ae275c50d806106ee0eb41d08a85156e0c7468e8991132e263c4cc89a512f626bc4a2894d1346232c4bc88d5125222142458b0501e60dbc1b8845508ae085c4188b13090e217440e88430c2a2d845db485d88ae1154079823714ae286c3b187670ec2)) (q (ReplayFast.packedGroup 6 0xbdc47a4e89863e24da743c3b110053a1643f8dc89d0714f42a384b69d033a041cd8391152d3a0654d8395156539f61c4837f152d27fe1f689fe9cf70c941b64e7584fe1c1a733ce13096616ca731c44107e611aa730c28b1c45312e6258d3c9caf038421383569cab03cc2d24e5187160e2453d4e4f833a0562726c39f0086091a724c22d0d853916145824f0e0938fe12787029c431c2c4ea828c9c27010401e85b29c1b06840834d2b8cb234aa6f9cdc11be538066b887150cf937ce6668ac89ba726244a48daf8ca619f251eca3d16821c545994d37805a00ac1ac4d0b8cea341e19687da9a0b1eac3d9870299ff19cc3ed4ce38cde1ae204dc35706ba0cb4107404b8136012a63bc381070629ea51ec7110e3e2cc251cc0f3151128d60bd859494630c5c15a8a2d85521c12514c4ad098a2842502c017065e2812512cdb310161c7c55e4a218dc21aea504c3f90e3e282450eccb310192866016802b06b92856020803f0d85284638189d50eb5283634b89c583aa27120efc6670e0a1a4c0ef89c4941307bc5e24a0581b228061ac8357056e083a4ffc31f071a07bc19e49f988820e0423549e18a4612da4eac703055e1c2a4e2c2ab041923d61928441070208841b688f508d526f65ab86670996149438149b383da2ee24d7c82f19c526964188d04803b27c400e499f93ba26924cec9d9133d26564e8899c931b27e44ca498b93ea26324c4c9ed1315261e4ea8988930b27244c34981938226124b6c9e9130125264f2896c928f27144a44945939a251a4a0c9e1128924ee4de894091e726ec49d403b805200ea018c9b50061027e00f88f2811f0b5404f404b8052012a024c0290091011e0498046808b024c02240478066011a022c0330089005600a808e8027004c04740118022023a00eca3500392696510801c933f287400e499d942a00724caca3d0039263651c801c931728c400e4989943200724c3ca0d00392616502801c930328b400e496d945200724a4ca090039251e508801c928b289400e49419402007249dc9ff00390216042801c8107020c00e40418082007201fc03f003900ee01d801c806300c400e48f393660072043c087003900f601e801c80b723cc02d407b928201ea004c941001124764a0891c90c725b4431484b92da212a423c96d108d198e4c68662908b263442248a1931a228243fc98d10fd21ee4c6887a9237267c48d48b9933e22e244fc99f113d21e64cf8878916f267445b48a5933a2292448c995112124de4d28e0083a326940e84935934a24da471c9a511c521d64d7887490cf26bc43348ff935e24d205ac8ff016923a647f88e8910f23fc4434169928a05a2498c9451275226e4a289308fa7262c3e9489993121f4a448c9850fa521d64c087d290e3261c3e94663928e198a437c9490cc5074644d81d090cf22640e84169912205a205ac875016901ee438807a90c721bc03d405b90ce016a430c86100b5212e431805a8013212c0044847908e0022422c84500112e5e3288c76971f00d45cb485d806e2e3a04ec09d10b9332e0208e1294cb00545324cbf8ca2383242fc66710bd31f61c78d3698a31d7c4d84c4f8cb231f2615c6d5189d2f363388d0690930dfc42440f9806a03e217ec09705f92eae3368baa85f7025c17d42ff812e0bfa0d7c095035d06b604a81ac819f008c06740d18046034217cc09705f107de01281f683e700940f941f5804a07d2113c037044d138e01c84e289cb00e427244c1804e1302261c027098515de04c8576808f00840234045804201122bcc0990af1117e3ef845e975b20ac73348d5874a215204fc09f11a92e8e1d08e3e96f301046654a59805e33fa2c0c03d1a1513be02084ee89e7010427944f5808213d2278c04109e1012e01d804a814302842c040e38056038a072c02b01c9039e01580e6862f027c18b4315813e0c520e0c09d0381012601d804892f701045d14103807a040a083c03d020d041601e8104846700fc119422f807e08ba084c03d0211133601784cc81d300ac0744319813e0c6210ac02d042908c601f8230846b00fc11a44cf805e133a268c02f09a1084e0168212841f00b41074211805a0842106c02d041925e60158e6292a314ec6f9494d8daa201246ac2a90631094e035843c80bf235402f847d04a60c4c50e8a5908b2116c047895100be25ec58888d507422adc1d68a8508fa0ddc1298a1d14b2116422d808f0a9a10fc2be894c91ab094c189805f143a296422c845b011e2de45858bad0d9a25e446a4b7984a6374c4bcc83904a725e4587805f14b210fc4ec82531626106440c8e0f0e82264e58689298ec2207a129c97b16222c3c12987d500be287452c845908b6023c21f892892f32c3c4bd8b1104a61f5402f8a1d14b2116422d808f087e20c4589892992f21f8458289b9161224a43f58993132a2de4410881f0e1a1c44306875d197e2c324bdc25300be287452c845913b20ebc3ee897b062620d436b88070b960124135826d03a608d24bdc2530fba25e2129c05f143a296422c845b011e25ec6d78253062625465d686cd11ab15f43e44253961e36bc4bd805f143a296422c845b011e10fc46a83af075a11ec1d08ab7063a207c58883770eba1d84586866d1856094c361856109da15a42e6864c91ab2c3c6d7897b00be287452c845908b6) (ReplayFast.packedGroup 6 0x25c3d14fd18bf63a545864c5388a231923a6c74d18a53f3e78f81ef14c53f362fd8b0694c317ac5304cfb9d2a2c9c4f68cfa9f97253c33f4e959d2a199c39c802d005e1a5a6f0cf2d126d18a63148de09f9317ec4ec4fc796923f162fd8b0e9f772d245788fb5088631e47dc4f97891210ac7074f61807200d42d1404790b6011a75ec24704860b0c17e4e9597a610b44d2483b863e3d8441d8fbd13fb37047e28e9513fa28dc5398aef08863eea4fec609063e1fa44c7899b16de215c2278fb9103e2a043b18ae91d7a2b8c2e087e113f93af63068ae50be22b8274acfc51f7a0c7c74a8a3714e62bbc580844307da0bdc0218ebd11f223dc65d88cd11c6091c12283f5078e0f14639881f03ca0b440c58f649d2b0c7c3f48991132e26644cd8c911bbe331c640885707ea2f6c6968e9518e6207c7dc87630ed2293c5098adf15d235e457187e11f2e2b8274ac443149e284c56f80431f063a527e2cfbd063e2d1c51989ef14de2bb422183ed0fd2264464888e307ea349c19f83c7078a31cc40f81e50316029c0af82cd00f6218c5af8841117e223c13c8ec702893d8618f8465106228ec53b8b4b16923ed458183951322265c4c789991922238c6ef8cc716de32041fa8dc11f7e3f0c227836f1cf62da410c8c73031e0b443b0807b1d0a22fc0568f609f8718345968fc18bce2c4a7dfc39507ea27dc53b8a3b008634b46bc8b211f063a5440f8bf70ed22cfc3f08b131f2f010c30485b90b5a16c426980eb0a0604642ba81871f2d3e0e11e85590a0535e6696804307ea185c30a8e95103e1da44318b5f112e3e0c0d785751af2046274ac81b1d2a15d43cd85371e053ef61ca838d15dd3eee75e83ed1f2323e447b88cd11c60fd46f783c71f220f127dcc3ed1d753ede57089ff16113af657783ed1d793ed67498b4a9f671a8c3e6859e9f631f7436588049f5f0fec7d6c72710193eae44f80431c9a03b428081f7097621027d4c2a510193e9e36386929f4b3ad455f4fa3844239ea7d0c65d04361a927cfc4ad1f3b14ec2674e1d9cd22dec0f68e1c9f37199c4ac86670d2e1a4c3d58b5709993e2626a8f889f33199436f4f979f062d7a7cac2c504893dc67b881ac9f27233419f4f9198e6207c0f2818b059a3d965af87611ec93e3e62488d69f1b133434b4cb3996636ca7c5ccb3067d3e262c2859e9f0f2ba46e18aea9f0b31247914e438b86390a7c1c3931a5a0fd45bd4ea588860fb47524f818eba1d8435d866d15d53dfe39886909efb13745804f7b938a1c227bcc6c50cca1d0c3494f1b8e1a3c6a7bbcb430ca62cd2389c5750e261e6a7bac6750fb53dce0218500833b06740614f7190c6225a7abc0431ead3dbe0b680b901c53db647188f69db7140c76d85049ed7113c7b4c2210fd22dc473d4f679d4e2c927b2c8b904f13d8e26985029ec309e41e54f5f83ca0d027aec7390d2d34b618f83f71a593d6e137870485370fec406829b07893d660c48e1a9eaf08f42ad85029eab1cac4d94a69864a29a2612c221184929265248011002a004c4c241df83be1f6a7a9cb0b1ea31d8c5874189831202b40a24f4f831a061408c4f4d911605127a5c013128d3d26009898a9d1b3a340674f4796b620327a2c0a50b0e16827a1c76b16793d0601180210006045a468c8d11902045a79fc6ef04f13cf65c8887097bf18545ef4f3b8ab6167a79cc61519793cde3ee86c29e6b2b0c3b18abe9e672b043b08ac29e6324a45604cf999f22062797c91b16bd3cb632b865510813cae25c86949e53199c3494f2796922fdc59f4f2583b60a32791c8d706de2084617c0eb185d33d62fb8b6d19e93c8643a894b0cfd3c7e0498097048d3c7616382d1047d128625089369d0b0dbc2458e8501f13c6e25c86969e331d8c57448bd828a22f413c4f1795ce3ba4368876315d927c64f287390e8627b43b089f09e2b2ccc3b08b309e272bac3b08aec9e23194c58d4e71876239c232fc65f11213c3e33a82830e093c360798a7a9e170054008803e9e13010c1224ebf8d2a1a440e98ebe9e0f222c45c82790792029c0a24eff8cca1cc477f4f058cce1cf434b4f0380861412780c6651dff1b143494edf83de19446c687771dbd3a5e32987731d2d3bf60f78b991bdd3bee0f786829df33ad459f4ef796921d8c59f4ef59b9a2c32779cd7515c13bc632d8eef8cba2d8a776c77b0d713bae1ca83f5863e0fd2774cae70d8e2ba2773c6091dcb03ac63f4ee39d8e24dc770c58b10893b7e3408b5f0a6e2dea76ec72f00b625a276dc49b09c93b6613a81d09daf114c4104ed58b763b4e3ef87fe9da3299c5158b7c9d9f07bc6cacc8b19221a046ca83409d9b03142ca4ecb8ec22da2764c76b16d13b1e32f8ec58b1224da761c21f04362d8a760c6950d223afe15c820c9d7b2ab47528b469d770bdc23543f587ea3ae60f5833c9d6f2c9475ac76316d13ace2c58589027e2d8a21bc513086e3492758cb0d1aae2c3a757c44f1cf53ab61178eab8036074c5d84ea98da21a4a753c44f170d3a9617b838d08d53a8e1d888069d4315ac2774e9f8cca1b1c3ee86b89d3b132425b4e9b9cfa1faa74cc6650d213a5e33f8b5f0e2e2dea74ac45308a22df2749c3950fd53a46423887c9d1f05045b94e878b923a1a746c87b10c1340e302860316da340a745ca61002a0044009894091eb)))) (q (q (ReplayFast.packedGroup 6 0x41844c58a1907d610a44c68c47988e335a83ac6091b8141ce2df9071906e325a837c6b920db1afc3c1822ea0d7195432b883ca0d309a413682d70631419e2df87fea0cb170c831c3b31005418682c89d89fe73fcc08b4a1d943a0cfa468c8d10681417e09a905d826206d4084505b85ee27e282cc5c51bf9415e26e889920ab226c6d150538c1a25024e8cccd13a1414635380f11d85413e38f801ca09b21d44d0504b8f0a38826e6c1f11b99412639e873b00d9411e110865b06e203d4422504581be0d5a821c06900ce1d62820c5a3207f29143534cc99992140a81ec22101e613740218da3125e24cc62c888711be091408c846706e540ee26f84e116c510c6217843100d92fe640c869302fa2fe281cc9a7101940de49b88d6a06b1d743e1503382e20f9a818c7d707c60fa4156843ca05f0f8c15683e8a05b1e6c5f787e885930b240e58276a05731c41f382df16c140a61048692a04f100c1c681ef204129c6224831d14e22d92812cd65191625d27edc6531fb6374270ec5771c3a248a811c407035611c2810c94f119a1bae33f84a98f9e0cf221bc935126e175c2ed84a90dd618442988436a03f195c19088909ddb19b4776501d8812406e395880ca02f195c190893694f329e438f8d89202d406601c901aa02f1d8c40e8559203200e440f90170322194438f8fd30f362f0c4908d110ab214cc2bb5019a0321c7c6c4501b96f6402a80cc7630ca21c7c3cd84f71a21405e3b1871f059e0b146558da50f3940565b7887506de0db432d80ed202703bc42e501187462152807c1990205403633786711311402e2ac900983222d7a803c36f059e0dc226ac58509aa168a802c0c906460cfa801c403071e23344a78345067a033406487cf064219fc34087290e5612ec5b94c5d8b2a05f462e4b778cb22dda710c7d91c414006009801500793ffe0df81349ffb184465e4efd872a3bf27fdc77b0d753fe62d9856916f13fde2658dc69f7b0264049850514a53ee6308881c9deb1c343998ef49ecb183458b4d79816e038a2dac3110f8d0d8e2fd85e71659077e2da80211556113c1b181de87eb0fd41e24363953e171c2e28a7b155a3fa468e41df940e290c1fc831f06c62ab44108c53103e31cc3ae87610ec62aa455387dd03be269c4d088cd11c20f141e3818b10c601ec43e88bf07ea2f141a18377014e057c0678803071e20dc54d43f5838e0a5c13c41df8fba19b41fc880d0e1a1c7c55286c703bd0d8e7f38cd6839307240fa40218b6a0c7c7b287e51b820d8c22783f50b9617142df8d79137e0e4c0104d799f7a35e47f38fb887eb0dec7fb83f49f7323dc7dc4ff794120fe45318bf714ce2f5c3638837149e3ee447c88f70cca23346248bc5101a36d60f18db487eb0fe418f8c731b66269c4d088cd1afe23845e283f5078a0f1c629881f03ca062c3b08279117e01ec01a836e9af3295c5428a1b160a2bcc6d989a71352220c46689111bbe35e27f2c8371d0d0d8e6e0844f06c5197e4728fe486c70dec5878a6f13de28cc1fc831f1b66269c4d088cd11c22f1419f83f5078a0f1c40f8c7303ca029c0c582cd1b9201ec42285e7117e2ca413c85d30cbd0086011802106c62f6c46889be9feb04647f9c88712653fb638f87a49ecb16d46e0837b089e3fb47f58a73146e0fe418f8ff30c22184c6d989a7134223344708bc507ea0f14629881f03ca3d927f9cfeb1656179c5884ff18e3e1e6a7f7cfe90fd13fb65a38feb9d263fa64c88fe7989236ca7f2c3c50dd2207a7dbc9a111fe1752530c8e9135920ee3f48be5048918a60a0813d019d16d67cb85b5063e37043148a61147629dc5a48af108860fb41c6883a94c33f147db85c50b7e17ac5308b049f6f3f141bd8fb7192223dc7dc8fe38bf62b827dcc4431f713ede7f185fb1f6d3f8e4148bd70bf62b847e1cb0b1e0f110c5fb4cfb97ee2c92530c31f0c2e18543068ae51446297c22183ed071a3ee447c88f7119a238c6f7833f07ea0f1c629881f03ca057c5af87611e0d18a641b8629169233ec5308b3703de3f0c59087df106e182418f880306ee113c7f1834119223c8a7f1c7df018a2c4c2d68fe18b2a3eee2fc8ef98956133a67dc5c5162529865eb8ef88c533f1431485c50b7e2c1467d86290b8a172c41b860d14c23eec7dec39315093eee7dd8fbd119e2e2c6e88b089f7b1d8440f8b0903de37446f7894b077e2e945d74fbb961a27647c84cfb8c5216fc41b8fbb19f63b2c58d4cfb8c1a298467d462996d21d8441b86291f7a3f247c8487390e618625ebc7dd17ad33ee7658cfa9fbf17145874fdd8ed6207a7e8c4b10aca13ba7dfc5f9099d3ef62fd8b0c9ba307bc6e84fbb906e3a5602e8e949f6b171440145b58b6a3e5e55785fb153d3e463008f9693fb188c3108f0a8b6b16d47de8fbb1f7a0c7c4fe483b9f223ee22dac83b063e11947e38fd116963ed45818dc1072a26444cb898f133218246488ddf198e2dbc6408fbf152a3f0c0df8b210b8219342a1844f06de39ec05080eb0442158459f87e10b693f466e08fd10bf62c427edcb8b10e13f5e6ef879a9fa33f442fd8af316d217ec629855d1faa184c7eb4fd983de090a7ebc3950fd2265c62c8fcf13223244775831f17b6322c5848a1b1dfa2d7c1fb8b7b0e4212fc77d4fd58bf617ac5834fd180ba3b2c7e84fd38132) (q (ReplayFast.packedGroup 6 0x431e3a58818a013002c49d8e0e9d7305c40ac4dd386fe0c7460e4d1b8aa2402250cd0c514320cac4a2844f0c02002c4c4893b19123ae250cc00b102e152c86289890e1a24ec01888f3013e18043a68c8900da252400e82b90ca61d841aa83770fd240b44c88c8b110a374c33f8baf0de2355c40f8d1b047a14cc0e382cb093a06444a2884d1b920f0448f8a18a18b002c49d87411c1d430e3ae8763142a25b2860c35706b60ea410750bf8fc21b0a7c8c00b1f21346e005808516c2346a85ec66d0ef61af27c8c8311f212dce0f681e716e542ee0f48321068142e60798114a16f1b5c40350b58dae2f1a659ccb3178942ce33687871dc542c63068d748a9f010c2a78f02a15f1cac202880ca15b0ffc0f88344a157160c3068d18a1531d8c3d150a78c262082852c40b019a0d1284fc583213d428e25d86550d0142862be87c090b708f42bc404590b6011284fc60d0b4142762b68702830f06140c38820a1230bdc2018e26a0b311ac7ccc80d1ebb312447b4eb992520072735c7630d5134de1678d369bfb07340e2833c9a6f0b0c23549f58cce3d724f8cd730b45153e280854f0af127b6848835a93d320cc04849e587fe3ae24eec3ff067a276614e846a93a316f42ca49c98ab21a8a4e0c2e708c126ee4668d7f10ae0cf41b682391207100c23548b78c2a13642cf44c18d9e201200fcd171a25003e4108c7310e5002e00589d8801b11245fb400b801e003400589b50982007c4e844c1801e0034005860d133e16e46fe44378dae0ed2031c8030ffe1b541da401f801a002c007801f13ea41644ce402f8b8a1652016c22109ba39da015c5650b6d007e4e089dd005600b400f89c908260d6a014c22f0d85007e4e0800f001a002c0148947003e2794031802f131901963b88bc2805f0dfc017802d0fd22644624843713d21994032443786fe1fa44cb8b9113223124017800f001a002c01682211a5622da032c86d0d2d018e1bf800f001a002c4a3801f00c6279420c87e50fd22644032870d086e2062032c88513ca10640328813086f20bc017802d0d323e6434b406593ca27745e9881913da27c4379881f04de20fa031c9e5083227740328063005e0034005802d0c9e1a5c39c89f1103e10fc1f083e3051e17ac0448158803f007c69b40b5905e206200fc1ef06fe0c741de84651376007c3f48991132e263c4cd8c8b1892324462c8b6f203a0d0419e840b21062dec692886111862224481908d086e03240a180b50f9a41dc340871f093e13047268e6b05f9423622b836f031e2082841c729101510de1bf81ef063a1fa44c88c91067a102c1a083bd111210dc803c0a7028510de1bf87e91322312480e801f063a324419e840b1376202c394886110f60d044dd800f001a007c005899d019e02ac21b89b58bce250205ac31d136a007c49b90170caa20f407680c901693eb62048fac9f93115c077836e9acf1fac6b385a2805334dc4e083bd001e00340058fc9062620e401489869f930dfc017800f001a002c016801d1b6227943f48991189236fc45bc80b13121c3419dc6670d2d00a60178029001e0034005802d06762794369908d19ee099c386873112da085c40589ed1b5634aa19dc37f063a26ec007800d003e002c3f48991132e263c6458c491922331c5c88b6f101e202c80e840b0e1a1ca438a8d2516f626247e487c70f8615c4366896d0ca224dc19d834103d219ec27d89bb136a007c26d84d7107a02bc1b7900721050cee32888b716de0c744da801f01560cec34084bb107a088c433836d059609ea846c02f005a1b4c34c5061881e3ffe42588ee9383270469bc00f001a002c4c685fb133927363288df0938327344e089c91a6e42344fa4d379382272469b844f064a26ec4da87eb1322263c63d8c4911c62dbc40f8dc118e60dbc1b6848b031e01ec45f8325089e0a6c4ee802b001e0034005802d06b20d6c1d083eb128e20341e282190cbe09e24e0c00f001a002c4e090611fde262a4e0c02b00520ddc1be837f138227d42e58ffea1371274288509991be0dc284bc0f70b41103642588ef0819425627885b6a11b2774015802d2119424e43a898ea1230fac3254c5f84420e2462f87e8a11f10a41ad4d3793ba0ddc1bf8d37139142361d28358a117104c1f0508985b60c5a843c7670c2a208a842c46f02ca11aa841c45716bd31ae30a8c6aa0ff08ac83ec30705d141ee66d880c93bb2774007800d0016267431f8dfca0a71154245881e9f9326ec007800d003e002c3ae877b103e20744b68455203232ba771c2890e092866771851093bb28641bb8fc9131e27744ec4fc9801e003400590610fd6262a4eec00f001a002c83d8dfd001e00340059061131628641bb87d9005e00b43f589911892202c386869713ca1c544c4905313ba3f2440e49dd91fe37f43ec875d10361c0c283800f001a002c2dc85e713ba25042c185d4a0a737f4007800d001620847e4c5b90bce414c4ee4a19801e0034005906113161f64017802d143226144ce8dfd20fa26547e4898d0fce2644624880b101e36cc38683eb128a1a5c4f28715131241fc21f83d72103297440f507f8c82124283ec00f001a002c830898b07221fac4c88c491a2641ee2fd898ca0f306fc24b507783de357266bc19f0255286603280630656286466b8fc90871335e007800d0016) (ReplayFast.packedGroup 6 0x1b1435d51c3829e0f9a8e0c2850e0946fe41c9106a37b229444e42f5880a0bd423551bb8aea12fc27d51b9837e1932803c5db0baa062c8034b598ca62d628dbc311092d46d602e87c30622383a080c101010546ce0cf80c29a67113c1928d32a363113c192837481f703ec04151af94f22b0a8d6c7c305520c528d5c05d0c7206f412787c6816302c40a151a98b7e16b28d3c76b1581469615b83e0a34723fc410881d0baa0b4c2ab8918972f13745cb51a1864a2ac28cfc53d0a4d350e1bc8d42a09b4134405519d95a607bc54c519b95b21c7c5695199817a055a800c05d002240028cbc6510cf9453607f85b0a25705e421e5109876212427d5c05d00260054008898c9e170b94733c05d1e15000e0018faa99430c946504021846e008228ac6730a2938061c1912a9b9b1b8c700478b8e323732360c7d51ccd1af636086bc8f131e24046878a9f5700d47d54e1d813238725b9c02516e540f61c0903ca07700e481d41df866e077a7cdc7311f353b0e01b8ec28a2b14548844a7186f229c283bc39520ed28a62578a289da3279c76851058ca644124f2c38d13c93fde3a28ff6a1c71e0c8714d1b8132346a805c039201539263388e48a1fb19d487e4e9d8cd23a72792c2dd1e49445e2b2914c8d0f1a1c88b500983aa4022807c0bd201d4036336900ca32b01740098011002a25b28c9c05d0026004400a8994a3230174008801500262852651c05d19453c2e0098f0aa31f005c1018e0aa31b100c6cdc3791b35462e19887daa313010c1cc8246a30f27141f05185802e038a8c1c6d1179d46065bd8d1aa2ff0fcc82d4c6d8c1231b28bec0df22f70e9c1ac517998f634728bbc3f9101945d6104917387420d528b8c44921a945be0ee822e9843085c610516da132257a8b5c6c70fba20128b4c8351d45459e0ee82349fff075410744119ffe10428b2c28b0e09458e20190272071352e2208d4a8dd7322c64886eaa2c311b423882c505f5457e18e8370a2bb03bc08c51298ca644a280dc777103e0b3c8aa43fb87f6406a61ccc3906e125ce18e8972a2b700640714fb18b923ec28acc2a1054e11c214fc29f05f5455e2268820a2ab1944352515383a6083a8a8c39b0fd1453e3918d24a29b12c4278514b8fd626448a4cc4918b5451e2e38da0a28b0c7419f4a29899228a2714c4dd1c51450e0c685a088630e141b942ef85de10c28a0c0c501d604b289fc6c7100144f63b4895aa2771014393864aa2731c9c406829f0f393cee2ae8f3a97bf32645ef51378896329a619c043073230ca89acce90f8d44ce1f9880ca26303941ad512f880a11aa896c5510aba1e6a895c449171144a63878cde896712cc2785127854211aa892c15507cd448e38a867e97eb2fd43f55121989238f288fc5d50dce2072688c71f1a2144767ae846ca23731246df5119895e133a88bc4af2199445649b911391ae2e227afc3211ebd444625c86908d831f54360510f913626643f3510d826604d405b8108a2171a043e78340a2131cec26387030ad612da883c3130f85436636490d8a20b1c3c3784f9d96ae3e72881ca7515ad44060bd8a5921ff00640724f6d88820c944fc8f6d078943f61458708a1eb0d641aa817921e943ee195835521f3106c20e806ca1ef0cb4335835906aa1a4c34a81790a9243d615d806c98cb0b1463250f38d9e3002878c80b101e1c941fe8d24a0a31f5c1f183e902fa0ab40364fb3977a32647d9859f0b4a1dd43e685850b0e41427d9cbbd19323eca877c2e708c6022c3c650ed8a9605f40364ee18b123b82875c16b02b143a63c086210add439e3008e0f191243962108818a1c71b34870c22b0d7535263948d48a0e71f7c83950df905e0c4c3e550dd903e31cc0c382c716bd436e197866d0fae0cb450a832b1c4214fc25684b10d721b0c1178dd521b31b343ad472d804e0094341405b80b625a439650d78cf212a25cdc7e9173634e2650c44f16d20db43ae8ca0948303640708158930329040098015002226024e6c31d1399435618e837906d9434e7d1836d06de08840798a8c9f472c647d18ace88630bd45be400b801610c24fec00b13f9400600590008e9b002c3a6504980164122244c00b0911340e0058d0297f3002c5fc4c5d8016317267cc00b19f133d60058cf49e17002c7854e4580163912730c00b1cc1021600580849c7f002c71f40838016020a01ec00b0079021e0058086807f002c01f4e138016384a020c00b008128560058a149ccf002c733409d801602724d7c00b135d38460058e108ea7002c3a94e0f8016383a711c00b1c45093e005824e9c17002c7054d0d80163432680c00b1a0132260058c889a1f002c68749a580162692604c00b18112e0e0058b82973f002c5cf4bb380162eca036c00b00d92dfe0058b7e96db002c5b650d182fa05c41f250cf90b231427ebcfd7132d43362a484cea127424c3f350cb8a761492862c4491045214642888f8a18705bc0ab500985560a3250cc00b218524ee418800b201210a40428a1912760e8418b82b5103124ee0058a19201210a4042893b1032431415a854b062e01b43aa817b04120d7250cc00b0852286449d90cb0912402440c874d0a961d5415c835d219a037c4ce50cd8bf6039250cc4291431432e2148177092e28661d2898b14322062864c60d10394026214882f2012))) (q (q (ReplayFast.packedGroup 6 0x467455851a7a34e2afa980c76b10494bfe3298ad6a5fb12ac27752fb968a1dac59f52f9874e0d5a97bc211057900a636787dd00514bd6008801ca5e708845bb52f1969a0de457752ef8fe21f6a976c82f0f8d4b4605c92d099a3334447487d2a4d70c7493552eb967a29e45a352e995ce100c55e52e783fe0af2972cb03168a2cfc5908b4923a22a52016cb3b15562bfc548802d1639474607991d0a5c72cf456d8ec916854b8617b8ae6a5bb28f496e8b36a5bf0a1c0f052dd968a1c3c5a452dba45e1fa296ccb0d15c20d8458752d785ce0b7c38252d5955a2b6c0108ac4a5a720e43e352d182da055a967c08d08c54b3655f8ab91582314455a52cb826204cc0b980e6a593196435252c7961a196458552c58cb2317a961cbf716914b065988b17165e2be495fc4dd17f54af61d19044a5772d147ee8b3ea5732d0c7ee8b3ca56f4ad440f4f439e862d0a95acb310ed62cba959ce810fdd4ac6046808b06b603948088460a55f19c45d452ad9676137457f4d719ae22cc432c8b2ea5570c3436f52a99ba22a7a953cabf15722b145618ac1219e2ad2952c31d06d94a8e18e8c248a83150426652a19fba262250cca190ec61d84806896ca02b1f842d94ef1a02a21d422a8ef0a53f1f5494ec51b0a961c0a71fc06d0a3638fa8e1c32b0e0a1cd412790f923854a6e0cf819907d14a661718460a52f066405e8108a52b2da456e529380d201ac21d5291826a2534025528f83de0e3412151b9907246e25facbf522a94a3610483a106b94a2e379888512ad269630089a4a51319942d985b10ad212ca943c18f02311dbe10f876f0d494a1618986cd04d5431e21790c697332e6419f52838efa1dfc8004f9d8faa38fc1278f9c8f7b01b491c87bca5031b4c8fd527f8fb60cb41978040a4fb1f641ac52618cca08a4930527b8cca1ae436186c9045d49e60fe8bb0a4ef08141ae527581fe4002939c0df13a149c633286c90d753a3e09e8e8e9d770e6c75d526f85c608ba936c711212140966e8870f204949ae1fc917724d329841e340e38b2a28d4071526789d60102932c40308d9498e78586bea4c31b2435f525f89d61b0a92ec2d90f8d496e4ec82f1048d49663c387852001495e3e487c1056a0c52450c8a110c14956291828ca4a706a45be525189d613b40088040933f00540088013133d493e90591910d5a16da926c54b00d9492e0bd80e4a49319c4337803c99070e7c02187ef1906045a923c39f008630b2922c2b1062d490e2b084eea483082c87a8696a47f07740eb8266a47b152c415923d092605dc03682af07ca0f840c983330bd6056291ec54b056a01b40b890d107c60b5419883170e660a3a91dc3af091e1244186817700d901963b98064a1bf1b3486f47bd81b60d5a3d9c7bd0f660af291cc427084a01b28dec4031a6e11ac19e89dd0472089c8de81f4a46f112434e881ea46b269c6894c9b88d6326c19e52338fbe16ec2d6523188420f4a917c38b070a2a023a4cd0d0e9248b640c8603001548ae21487d706aa206415c92298a961d52913c82b1a0548960fd83548e931d24005522393fe194462b521f8b8a20dc401521d93223124629921f243a48863b38fb8a43b114c7d7921ca43f314c4c88c491f5e20846398613243b2f0c878521b882e10540365219863a260a211c423084201b290bc50b16f948562248ae29b230d546c8835aa1cf20b48734ea18d763a8435f521389ba183457b4919903e31cc48c5127854e449a4ecc2a313b148461c083270432353a876c77d0efe004202ec05d21d9414602e9050a1eb017487a50fb80ba43ea873c05d21cd43de02e90f69f2301747c8400b80ba002a4fec05d13f91d3602e874ca0930174824448980ba1222681c05d1a052fe602e8bf898bb017462e4cf980ba33e2722c05d1c89398602e8e609c7f017471f401380ba004a008c05d0021005602e8014935f01744d74e1180ba38423a9c05d0ea5383e02e8e0e9c470174711424f80ba093a686c05d1a19340602e8d00991301746444d0f80ba343a4d2c05d1349302602e8c08970701745c14b9f80ba2e7a5d9c05d1765012602e804892f701744bd406d80ba01b25bfc05d16fd2db602e8b6c881b0a9c2064eb987ce0f840cd8eb8a41f07c45dc82a7067948366338b2ca41701747338011002a004c02086bca41301742f985ef00d904e643081391b91448e3299122a40f0adc109520580ba01241315203871e4012900c6690cd6262a8ffc05d001620648fec2b906b53d2602e80151e9147ee02e820920521a542a490f4a3f311245764e0d8b5638328fbcbbd16de35048fac7cf06e147ce1c2914aa3e319342a180a0a1f3017487c51ef82fa10e28f6c2bb05720d727aecf5d226547ae06d83a3013547a643c8894a3cf01745b687049e97017400a8f4aa3cb05c48cc51e38b62478605b810284c3068c13051df85ca08ba8eec05d0bf217f4036428d8e121c0c170828ca3b701740098011002a25128ecc2df051933d602e882b19e9475e1d784c123ae2afa260c7dd0981475e1d790b7158620dc40386d5157a29e48eacac723a717ec55b50b7875e20d485b51d189ba314452285a4833b1f640d0819ca39f15942588524a39b006c28f828ea397017428d85ed00d947263ee86cf0d75471e1998331130946660cc9198a1d313b42be90e8a38b) (ReplayFast.packedGroup 6 0x50e61c28389153550de410881d282650d63b58dcca867504c41054318d0a1f6aa17cce71c7d392e1988e4aa81f0cc4a07542d954e1dac55453fba7f62d343f4899717224d9c40f9413259250ae2248aeaa7f72d0c5a393fb169550a60a983e8a84f0ccc3ed5425999a464aa11c01d14322072a10c37b008603cc61c541f8ad215b436152df866219c496f822d0025507614081e0a8371f5c1989418849b09341744f699ed22abaa0cc085010e020c98a54178ec22d22a0ac9b12821504e2248ae8a8232bec6978adea81f0a2c1f452b795ce112495b52bd8656104c95e540d8892502e573871515d5502626593209b9b33345754d539aa63732a03cb1915c634bc58d540596162b846978b0ca63b2654224931ca807333c4ca52dfa5be004aa00cb9114e944c61958413202244c29ffd0fd010e4ff638193a10f1d4fee71d89a71afa31ec5bb8b3d169e2ba29fcc92916894fde59f8b49001a2bc29f5c7d70fee4fac15b8356a7eb29e456953f383be2af27d2c1df1f4a2b0a9f8cad527df2b640068ac8a7db4d9c5b453eb8fae1fdc1ac53e99b022a5a9f3c5cb20e100b60168ac2a7cb0d6c1aa83ab01c94f8e30493c69b27364c989832d13154f8656e8b3f16923c1c5784e078442381a9efc80f26722ac46898ac8a7634ce49d88ab09c13203c4058e090e222b6462d8aeca3b7020c8ed508184de42029eecec30d4d4f6e0798a68a7b32b5c9c18aa8a7af1efc24a53c1903a2084998d3310ed64f029eac56909e12f9e3f38be71e054f4e5a48b3f20ba2fda9e8cb6915b14f3e388879ca79b4d9c9e5cb69270e207a9e4c0c506b54f1e9b3881ca78b2b640ef8ac2a7872b5c0ef8ac0817b02f401e497d97aa25f29e0cad508862ba29dfc16b01814ef613f93bb86060af29c1c32507124e0a84ec52121393c6678c8aeca77318249ce416f82de03029dbc2f71ed94ed65b48adaa7672c646b18a8c87930f241e382cb04f14ec62018ac8a3b73d248ed8fab23e6464a9d7cbdb138d4eb626e8d40a7572b3c57184411f454ea61928df0914322840f952e1a5c22a92724d1911c9228526e7c3251b9d4e9e05b803ca74b110457053a3877628029c5cb0927162c4a9d0c70305c21c229cfcb6915a54e7640e939b0ec6370456c539b9b822b529cccb4d0fd14e5e561837f067d4e560fc81e0a72702243c753918e3e45da9c7c20506a94e3653c8aeca7172c3c53c8b0aa7130ab41ad538788922b229c2c5b3016e384a9c1c44f18494b46968835aa3430c748d053818f060c2c969505d889e2b72502c135140a41729bfc44f15ad4dee56e8b3f1d922d129bccadd08862bc299dcadb15de110c95c533195ae110c5754f6983de2b1a636cadd16962abc578838908823da21e6c43f18da0f349a3933b26621b443639373903e4d9e9b387630ec22ce29b3cb3b0ed62d029a9d2cd1b564d3a965c3a506ad4ac630e856ea5570cac9b344798da2133a1e6d347266213243468c6d2676254425784ab095a151c25c93530bda01b49558b1108f21f8c3ed83d9079a17949be861d002911e600c81090bda01b421f86c900964dec9be801508c218749bc85e50ae218f41ed83d9057a4ac423c92cb26e54de630e85e50ade0f649bc537d85be0b6415e537b887e0f449bd53739d36265c663881f26e61d8458752ab8c3617941ed83d107b20af43ed82d90fc24aac230536f8e222bb29a9d3310d1a31b49a3933b12a212ac25685470bda01b49a985e507b60f4415e87bf26dd4dee61385e4a67712bc256870925ae2d5c1ed85e503464cea9bcc6af0fb54dde3f085aca6eb0dfc55e537395522bf47818a8ea6e30a14384536f8f660af492e87af26db15bc00a4951834625429b5c7e10fb60ccc1988e129e233c4458b536996724a8c55453678662084299bc7d90cea4cda941d00125061484383536596422b1c4b98a94a6430cac9905363a5ae0a1438287090a421e3a9b0c19f20014d7e1dc8496a6bb177c381856d0f1d4d6e56d8db315894d6662d8ae0a6af0e2461253558fb6342c1978082a64700642919322a6a71874317862d24ba00529a8c5ed00d931b66369347003212b4991534ba6962c329a7cac31b7e2b029a6d1a716d14d2e7ee8b0aa69305ec0be835aa59f022c96753478bce29629a2cacf01e629fa966d2cd15854d0e91c928ca68311ec23e864ca67f2c4c99ec3f315c14cee2b68014a6730fe41f98ab2a66f030c0414f6995ba2cfc5a58f69155d4cd65698c5b15cd4cce91c8356a4bb0b9c92e53318bce4caa997c8350b694cb62a384cea6474c8c2f249518116066c4a885e4a657151c2685329905639c2976c31125d94c9e0058334a64b193423d8802a64705c40cd8156a64343e41ad52eb966a4bac5a5531f87162a2a98ec9891fba25b28decdfd2379364e91c832f1b253d0657e8aa916722c6c7a08a8ea6371ba41e25319968a2cfc53a8aaea62f2adc0ef8acca2072b548818a98a62b1e348c8453b8a7612b42664fa39f462a82989d23906b54c4656d8ac5063e0f1a987cadd03be2b1a7b9cacf03be2ae2779cef315993d0626e8f72937f3d044df530d95ae1c4456c51d1961a2c145798b0b150a4744587530b95c62b7c5748c5115d94c2618f83ed078d4c1e95c87e718f6207c8d3923526092f765ee89caa60b2bac7ee8ae8a60725442568086a33b)) (q (ReplayFast.packedGroup 6 0x4822015c5e7005529363b58a4c90cf0794190821b10cd390663883e705be0a3a4c2d23516891eae59f8aaf16962bc4563839b2545173615b843c805717a42f6806d0da61eac01589850656082c87d9011226217340aa88fd205e30ee2be9340930b20e4a3e843f08b2116c95c8e7d103e1d748d385b526d215f47ee9194805717a42f6806d0da605244c28c3b0656082c989913102aa23f405b802b0bc930ee2f485ed00da1b4c61d85ad191e445c2f281551f361f6c1ec947c987717a42f6806d062220e490d86410b824d7a4c2c5e9243617b403687d50fae1a5c100820b138a51f41f3843f08b205542f08985257612da4c2c98512da262c4a3838925451eae58981490da617a42f6806d18761eac87c820b0d2e19a43358e41087e4d2a720cc7102aa26723d5ce810f56269c9b6880f290650ec720941528251eae63d87ab25663df459e4c3b82921b4c2f485ed00da3ac48cc90f90656082c3ed835b0cd219ac9d385b7222e30ec020519982921b4c2f485ed00da3ac48cc84d30f56269c407936d29062feca098e40a60717940aa828104fa010495dc4e707991eae6be8c7b25661eaa8ccc5e90bda01b436981490b5a16dc31f863d0b8246640cf925d08c146668cc87d90d2e403c4e292a7856e0f928ccd00f205d3e6e334866b00793ac63ea87d70d2e082c4e282b707c210fc95d843f2572336c407936d1c8350ec40f47ab967a2fec5a141498a8e04a40a485e728d90f3600a81530bc905262f585e72656179c09486c50d921a343428eb10a8e0f3429d84cd0032006c25585e502e201b47208157011602240c98b1302922d5c5ba875d0d5e0ab415487ab091a0ddc9da8acd1e831fa44c78b6f19411eae3d58b1082931e3498b8b111e8249ec3eb81489c8301b49b88b1316221f9c4c88c4914cb202c7208b0e8feb4ddc2e08a648253179c2a3812909a10cd65778403158904a62f585471d62179c0949347095a12ac19a946b0f761b5400c8685079a17940b8815700da022c0c993fd0fea20dc8f887fd09220acc24a47f5a6f638249b389a71afa4c2c6ac91028fe31fd43f891f0866b17ac19a4f418f562c4a19ac129268e12b475885e5003205c40ab808b0bce1a1419a93fd26ce33e640f8789889e2b3219ac129268e12b475885e5003205c40ab81930bce151c03684ab00361a3434283cd0da60cd47cd8b5716ea1d743d782ad09262c4c3d593b4866b17940b881570112022c2a3806d05221e443c48cf906220af491c833499f32c4c99d87ab959a47cc57047898a8e05c403691990b5e16dc31f863d0b821f5c2da87c7220231b4159835b27be4c1c998948482531eac34686850bce3ac42a383cd097204a436a8f8d0a76006425585e502e2054c0369371235217ac0b8801901ce1e2402587bb252e33e490d93bb002a15bc2b8863d0c8a04b4a328b0f05d62c4c7a093670f453d064bb8975122231246df8f40a35343e419593e499f32c4c3d98943934e35f49858869a6ce274a3ddc7df235104a62f585e71d62151c1e6812900da053c0be90d107c60cc419985e52606148c290828901060936009899c8253179c2a380670f561a1475883cd0a76133436f9371003212ac3c494610252054c3dd824d16222c4c9538ae10f660e4468b424d879a3ac42f3854700ce14ec26687ab0dbe1a149b8878928c2054c3dd8019095604a42e7859704991eee25580670a8e486ca2c830d002a15bc32183018c8a124a126c6df27ee4d9c3c487b31352377ca21881f23f21eec00a827d06020ba4126821707d64fea3ddcfd3103e06442a6856f0ae21e8c3cd861918ca1c444a18a2f10991ece407880b269e4db4201936e8f571b4434685e71d62151c29d84cd003212ac2f2817102a601b40948869084233e43dd87ab28e61eca094c68d26420cac87d80e5025250c408e85af0fc521a62f385470a763ac426685e502e21a1403693710956006c36983cd046251f4434875d28ea5214a408ae91a262afaa42c9a718f64acca20881ea9035204a41c957172231244cb92b3158a344c5775481a9022ab453a8b42a9033a6c4c88c4926da4b24a3fc221153d4db65608d1315d521a62f2815326da4ac443480149d032c7c7408b1f1572007c57152b18afa4ac29b6c7bf060a4db2a3ec8390622486c249848f037e0ee2a3dd32106560aaca255479954e504c86954778ca22492a3acaf1167e34bc5a2547384fa4db2a38c041007a16baa30c5e528c240bc1999302a8df0c4490d82bca8db1b1c268546b8da21342a34c2ad0e11519e90d83e4a8cb124c3fd848ca8c72b2c54e8afb1c0e2b7a89ac12309193ac62f394630c1244d475843358fc60cd289ac5470bda01b49a3945d060a18bc3169134a8c74d1c6748b56a8c30cc414083e8a8bf1e340144a0181ca2802a2ec61d0c3e0052a2dc32b0fb54c2e9858aeaa8b31a3426393bba4364eec03654578616124a955c3d525560af2a2acaa114ea2c62a1ac7d707c1430ea1a881c829348e4861835b06aa05241d180e4a5a3324419e50c3a1864b42a29c71515ad51462278ad49a6b34d4542544f88922acaa26cab703de2a7aa25d0f907c151263048eb0a88f1824a215445882a4eeaa21c8211b9a355c8fc53bb84fa4eeaa20c44915dd50fe6668ae6a87b3334570543ba34e1dac59f840315d1093613e824d0579) (ReplayFast.packedGroup 6 0x2c4a95cc51b21f9097e2f3825ea3670ccc95c91b300215246339852325063b8c1e6548f97a21c1aa46c14f0bc9522ea09881e84bf51cc12f948980be2c4c5708d21156d097e2f4825ea90f06f4029425fa90e096412f90faa90b106c1879484a90f43e48769485850a081415e4e618cea0cc4730548386664ae2a40c8cd246913863ba84e10d4551f67aa8b5b215d51ce01586dca5cf0a0c973546d865643e4a2b546b812a025c2374f4b80223d2aa30c0b906b551663bf830b08b246ac249545787c60f840a79414a8773c7440f82c5059e08fa4f0c67313c150be10f877722a95056142806ca7f7264462493e3880e203a9eccc4921054f4e01c80370d4d44be178912e9fff0aac7ff53bb89a603ac2d753af89c61a9a84dc55521354e669b78990a707064c0b581c09dbf1dd476f537b83de448a9b7cc491bc54da659d8d2b168149060359240a6bf0e6c1ce8a7aa19f2b3414dcd5915c100ae2f5802a829b17940b8904880570a6c59e814d168e1d8c01593b4a103036c1ae4dcb8cb61a8a506d12d0ab225dc6be8bfa85370a6c015814d02521b7c50693d30412199c34b87e716bb1c345ae4dad9e322da2506d3ed0fce2b5c56e8ad92236264214dc14d053600ac50691a10cce1f9c227881f1e6a3bdc4c88c4918f60fe48bb870d21012e3626e8dcb1c5128360a6802b0dbe0a6c0948acd141a3c149044a0d840e482214dc02b029a0a6a4c5c4db17f50a6e2e793ed0535249e1bf8ab685374d9c5078a4b15ba2b2c56a8ad915ae2ac4867871106fe40b440e881f0ae6115c22a8872829b0a6c39886670da600ac09489270d2e078c1058203051a146c291806d141a2ab45808adb13160cbc0a680d70fb6030c0758b3d0fc60c9411080fd1526010c1c38c38941b04a4493829b0e62199c34b820b0056080c369828d0a3601b429181e3141a2e343f18dad2706375c4a351cb864a4d5a6d6cdd712d92e360f1828d0a46146c0368a0d171a251c192844f065e053406b87e70186263c07580fd16de39441b74b8d87120a3428d806d0a46078c50687e9131e2dbc5c6896d14d20cbc0a680d71b592e36146851b00da148c0f18f6b141b2b2c56a8a99128a472c197814d01ae08843f487db0186265c3f18c5901fa090c0218a7e924f00ac14d87310da604a45c68a0c8af321344938578941b283456d508191ca42041e24b8d80560a6c39886d302522e329a8c3f9063e0f12823c65d208d4a1e0c392869f2b0e541cf8a7c984b087c7ca4b8d941a2e3456a4a0d8cce28345b44b8da34239f474d899119224ebc4c78b6f132e2e443338a0f14962a645588221184a0dc422a8b8d141b1d745068704971b20743528fa10d52402c32d8841014a2e341a045798a02140c2998578a5c706ac5be429b80564dec01586d325c60a6c3f351cb87122a6214dc991132e31ec6248b9122064d7c9b48b39064a113c14d865f10190a6e4c7832526be0e245b7899111c63124227829b07fa4d448e5536994ea4f62094c68b02514d7e5538ec915514d465338a2b13ce2ce438d8325211a2da40328d248f670fac83d402b80561ecc9a3c73d21d94cae3049307904220748fc876328251ece3d9930700564cc4195841b055e4caa9a0c41526770abc1f053318a961d5a3d9c5e7260e1b7c02f93070f654cae1f0930b887e4dca3d9d3f70f66269c63d9367103e4e64a20530780564aee3a390eca39726444cb8c491722202c98c5125863a2ad49d68a96a13b0c2c1744f9b9afe4352740cb0309ba2c82015c5eb0055177e1108a75063a2e4c6a7433b86664492015cf9b0cce00ac19d909d0bbe4ff219dc14900563e6c19d866723963a049ff92bb0a36148414582010e0a01b43c792d721a13a061998155257217949b192d70a3614840368e8100214aee0a491cb010e02143c7870524030a1487651cb8a4612dc381856b27f93e6e01591cb27c61f649b38f9b257648027cdc7d926ce3e6c95dcd2325713e6e33586690faa3e6c043896d131201040418085130e00742db92baa397472c87652bba19e267a8e5d1cb0292081c34b52b982aa4a9e81790eca39700ac36f4db9989238ea613c9c5254e0832015cdb90056199c369814923961a5c10586090cce309c21f942f029e107463847bd87461ef28e5c667141a33a43824db98056199c77192830da605246dc8f4902a64ae434b820b23961792740c19f1d014ae633392831dc63d2434b81530cce27145ba87090a36271495c820d00da0cc40be83e6a5730adc10083e70666262a7a4c0111e9136e60158667029236e434b91b9841643b2740c17b018536e601586671dc64a0c36981491d02199c3f38697132e2e444e28b750e0a1c243ae881f087e271495c9195002600444cf8947130e13746dc4ee38efe3b8a723d2d71c8d43b62f493509d031b4c0a48e8121da2c2a84ac5c123713a0633392830d2e2714382875d0efe348c4e28e8102a64252876c6d3029243b45795095938a425400987d7234b46941065095802a400484a52838a421df438150ed8cce1a5c4e287050e121d742b3877f0a36445c40f843f257243b49418f4aa573054c95391caa50710fc4e281e32506004c2d78221089208342e0924728fa2a02959c45928ad00ae01586092547179c585881d23331dac5864f7d84164c82758cbc311820bf2740c3e5056e))))) (q (q (q (ReplayFast.packedGroup 6 0x304c0ab90352a82199c0a6844f1e0e2cec553832522fe23dc5e88f5a9e0f3c1c5875035a9f620cca9e954d159a2b84024954f18ee40d46bf93ab299a0c94a3c554f84120ea487b826d04d20c2411a54cd98ee533481a8d7f1a8940d622183f311f2269c2359133103e0bac3869034a99b2a3c5418a7b0cb25332aa6c5cb0756201a0abc1572a972b34aa4cb0b2a8f3ad45875541a6ce35620abc15718253dee33387310d221a4c29d8f7a82af53ec0ab8b04aa7f0ecc4034157aa821f54aa28979252e54fc41985cb100e0ecc025812d037606d43a981570d22006452c55458faa1794876853b0e8e1a42aa1d52d070629f2aa0c8330ffe172ca9fcae1159a2adc54280f31a850536333814caa7b199c39886910d2614ec1058203051954ee33387310d221a4c29d820703fa0a324bfc8b512fd54e61018bb0829b08248148bb10e7a0532a9bc53b2a6b4e8480487089e57078c7954c1398262c4a769c3ab1009350e1928d429d4720dc2e58ea29a8b0c941c18d4498274e2c7698c12aa6319340bb8195038154be6bf9234aa071f2c3e487370f213b4e5858b091da60e941d783b123422bcca1091e516093b4e566883329f654bc7698acd274a2c2456683ab0766540a609cacd182654c2903c31304d609b40e992070426125c15c8e7298272c2c58494fb1066201c2e585bf182554ce189826b04da074c11a82e505c61f243248494982701244eb8a57150a2bcc5828789064a137407984e106ea085c609947e89c3194446b88db126e2e442c2858709c232b470b885caa6353ec41988072a5f172c2df93a4aa5b0de41be8a80a74b2b8454293a5160a0c941c18b892a57452446b54afa95e2c22a94c8912469350e91a8d7f1a853e4e7c99234aa4f0de47915525856e01b2a91c0b902da0392a90c54b0a861f2a812cb1715722b8c55090251635177e1c085dea9f7179ca7d8b0aa4db2a84571926d1635547e5b48ab0aa3b20dc2e581bf076247c4045910caa37196479e55198daa077aa8bc97d0a053cf679e8924830307a40c0551585c608d2a89c763166554462e5812f0c8e200a9c9c08b2725543e41b848eaa1b152c3ad4d078cd6341aa7dc5e729f54bd600992f49993332435154fba9f62c3c75a8acc948b2914354518f865a463aa85c3ab0b96036c0dd9290aa13041c061550785620acc1ad54c1802253029fad3f515b153ee2f38b0b0bce53ea502c0df0756172450255059b2a255a904ce8701be4fac90454fb80561b44a7d8b08a94b368c0798387294a24caa81ca9f156e2b84a40d48113fd540644d8898a9f72b3401591e50dae53eaa10ca9f28fe2adca26942115094f5e41986d700960ec40df85cb02661934886819f27ad53ee57994fb160953fe0df85cb026644340cf8490a9f7194426e8a9f0f1235044af8b9111be53ec6e054fd8032040a8f2c7df0b7e323c2d6911723c953ee566947f064a0dd42cd8870a9f31dac58d54f78ed62bf2a7ac2b1056e124aa79c37b158953c679e8d40a3cb47942f254ef81e60e1c1b854ed840e0af2934c32507e644cc2209268a9d7082c34b54e995b22a646b28ac8917b0e1457542c196321d7c58e418188d611b416081811179539e55e8651157d495657683ed15850536291814d24a953961038f04a9c714844ea54e18a422842a6fcb7f055a10e2a6ecad323e62b9aa6dc197033e04caa6cd3351016203c8cd871f07e62bb2827c0110026413c4a454d7874207ec1ae533387424ccaa6ac425271d534e1d08356a9a30c3424654cf9c0e2cf2a66c4dd2997381c5c98d40a507199c94154c9959a51fc73d54c7849e4a0a7adc3f31892238c89983c50e1a3d6aa62c325126d530e533948914a55306009801512910da6353836910e952fe19283c6a6734ce44064ba182aa2e8419d54bd8e0a1f641f454bb8fae0d5a97cc7d701b64be2a5cc0fd007952de142833aa96b0b740ed82348db30dfc698425f85160782015c25f00561b62a59c17302ea0d5aa58ca7f1502316c54a54af961e29e458954ad963a29e459054ab8156033a95cc73525715076198941c97ff1a045ff8d9aa9530b7c1f154a7855a1f545bf54a591be0dcaa51c27d07c15286127877f1ce9527690d845909254a8e00b80e499b70e84102826284bf17ac66d825f2545522604c809314b61374281547389ba395266dc5e719b53bce90d945699b72c44a398ef32912336a779d49d04be51cc2f48821087e3bcca4fc313074220e491c848ea93b097c410843f293717a4a364b5b8f162d6c80e425f8bce097c58854858e6e521212fc5e704bd526620d820506560d527f4cad71fd22b02a4ac81b12e5097e12f802b0b9e52645318a27165e4ad457c8b310fce265c5c88d2b17f626c4a4a549984be2c4c3f39399161952567ee82cf0ab20644439425f84be524e39b90ec84bf097c8765255803619cc92a4d6f9072014a12fc5e704bd0a0e0fc82830579097e12f8d6f19b72c4c66d8acd1b662ada83cc3ad20f135be66d8d6ea8c3034c8bd4d6fa8e6097c5898205061e35bca3082bd0ce609fc941949500295186102830f0c1235bc15e828304fe524ca3085e50a420044a4ad49526b1525e56a8c5b15d1525641c81b700a54d669ac8acca8c30cbca305493928a020c043803b007e316c13183a12325097e12f873724121f9c4c88c4910da) (q (ReplayFast.packedGroup 6 0x14549859054a31f0e948c793fea0ab43b42f685e900c620dc615804b0bd61454a418f8d1626547482a87cd153e4d9c53289a71afa3604585505596164d9c82a831d160a4b1c79e8af2a0ab4b3455a8a7d1572257426e90548a2b17ac28a938a92db52b458c4943951a2a4453c8a8a8a2b018c28a86670bda43b4824828526c64dc42f0946680c717ac9c585eb00c649b43ea87d712da250a7c6c20b2351250ea3a937323f250ac4a18dbe92db25b4230934725ad25b628a948328ae51b4aac896d281e053c82485cd1f1925b600e896d001a2652aacc52321da01749b8526d8bd649b49c554bd9e32207a9a9cbd10e154c76aac8ae8a4db49b421f94bd26e549b687694bd0bd6520c8c5931d0cd21f6c195926d0daa081c349870d2ad62c4a936d3672b164d4c9b9941323f250ac6d58a9f24da1c4426e909115bd36aea0991f9285636ac6df54bd8cce17b4876904926e20a149b1918b0a42178429194bd290602143c755a3830e11b2031c5eb0116054c03187d50bca17a487690510a76065c3f894db271555ae4a1880aa9b71a5415c869080c717ac031938a92a30c741bc8f8a80c7536c03189512616054ca4181050c8206924a8c5271eea020c19989068ebf149c0a99483281e020a293c089011655aa031d4db2b46149c9b38d230bd6054ca41875f020a06943ed86470656018a293c15301161b543ff86470bd243b447e8207020a06942f289510a4e19a434a54db8116172c0da95a32b4a012cad394db033e0eac096817b01ce56a62f488fcab4f172cad2808b036a47c40a985eb29061d7c2e595a5009617943ed918b0bda14ec19580e71d821fec09a55a587662532ad1c08b01121e3c0a986670bda43b4824828526c652f2ad0c06900ce1d6aacfd199161536ae6d58bfaab3b27ac5178a6b16f9566e4f18a2714c62df271ac041007a16da4eec3af106a38d20c0cdef13ba4c240c083c4ab3335d456a4e0d8dae56325d0c32b0fb63dd402081551742189c706801101860d3ca54518b8cd6462aa54d4a907cd565e3e587c105b60c52acacafb29ee274aac5d58b15e1564e38a8ac09eeb0cc47ba55878b5a16c488b9586ab231d4c3484e438756390aac7c36f14d24e1aac6c3b31c85555e36a83a92aad562e5a28ac7167e177c557519fa33e1792ac4c37907022a5a698c3791a6143160bc80e89f0f4d9c8628f86ab0f403c2f25585856e085221ec2bb0879560e15d950ca0cb1f7c83255818a921342abfcb0b15c20034587557d95663cd44e94f8b9f16203aabbcfff07c14ae619488449327264c58751c3865619d4145957b23861df4009815307ce4ae487c4ba182aa2e84abb85e4aaf71dfc14491c2aaf33ffc10782b7067555de28d90f88ebf19ac334801d131226344a389950ebe25b26d2c06900ce1d5a3afc75f0e223692abac6670656080c12f557380ce082c5d953ff865643e487d83570416548c7204da5a5e636946b2535d875655ba28ac6670e76146c9d093fd26ba14542f2815527fd55c636a83a923f555be19590f921f60d5c10580db00d9372e817828e89bf137c6e5556d8da23dfa222c445207548de18e8379246e54a26a8ca9f071a51fc6a851af957e2af48d78ac6aad7148c1e655698a461c2aab3c821103a10fc3ae8e60aa530c74a94548d8a425234a6355658a460a2c04154ada95a2c5aab1c0f701ea2d8aab0c24f25a5557e2e5910ca0eb41d4566555d8702353aaadc6d5205155669c68ae6aaaf08246d6955584da09a416b82349eff199c7bf5075a0ea0532aa9d2f31535554641c830b0e621dfc3e15237a46e353aa9fc6d72a7d553e1da8806aa8703cc54155419d4606fc1d885cb0dae012c8865207875e481c85b5537861254da126c011002a09324c3c011002a004c4c3553d876638caa9dc75f161954de36b87c2a1e3258c4384faf9f5e43c2927c333249d48f63f0923c902f205c5d651eb884e47aa99bc673266d431e41690c71c1d506e2ff8c089d2f1dc474b4e1d8e5a3872993c423264d481e41c9206a36705548d950dd812e4372892c7cf22494f5e9eb8ea29d63025c75847f589d61fd2927c7d9283539061958e40a47b40049274817902e48f28d5c63b235547fe03591fea3ef08848fb51eb80ce47aa815c32b2055413e00a904ea8df01aca37547b80d651ea3b7c6590edd46d641c91b4a943019ca504cdb861a336a433c65d10cd4bb63a592eca5131f549444f5f872a3d7a722c6751c8953362329542a13714bc84d52f1866e4bc28e6c08d239944062c991009fef19947fb4e9590623a520b7c3d502dd4efe0c993bea38f0cac8e350eb832643aa865c4ad2195017615d805ca8f3025404b84709e531ce479452838e624a0a9f8c6670e721a44a9b8692a3cb35c449b50f7960a2b846a28a84829b17ac0a64f5b97a21f0a72dce5b160905368f2814c982736b4104826d04d20c1c11a498395ae34bc56a414d982653ec0a68983074a20dc61b87d71eb640d62f492389eb746e41aa4f0796d22b3a6a3c5871a8d36b610190f6930705346098b132a9653ec6d68b05159a53ec75191a11616275c52b8a1b156e1e245869199150a0fe44b9837d11ae32444718983200a2f149a88585104a071c13986150c2e2d8a0a6c14d162536b6a9d8f7a82af172ca9f414d9826055c81a93f11826055c81a8dad29f6) (ReplayFast.packedGroup 6 0x23520ffc0e500c612bc22d845911fa20cc368824d03fe4aec5db44af80c6039427980892a8212bc27a8a58895f0c2c41986d1095e32d4170921b293a0f840de87d70ea639cc3ff44f380c603942798a0111fb13d402588fd14b32adc18e8a58940320cc3688ea3009206c47bd879103fe32d45db921b0f4f39bc3a944f380c6439c07284af09ea012c3d388fd0612520c0828e37049a280482184f30bd2486c1f0831b14b32c145858af328422c22500c57d265e43b247ed3d70c3e4c2a3d3c5e91de61f64184948d0ebe0932174c57d05d113d641986d7240e055c02444af90661b44751804903620ba42bf921b25761f0c2578311138a083419883e0895f1b446fd84af0d250ba63e481ff862243b20d8c833075e54cc85b40e581ca0ba419581b105c20b9c1f085e921f106c60318a5903620ba407281ff05be5014abd91c30bd219cc87c833b010907fe27a90f90afe07fa27ac32b18e20f840a781551ffe4f92174c1b100c6439c5898b0b15c22adca978d5083ff20cc876827d060a1f1c174805d1cbe08c2072c1b114b2018c18480e5173e0cac0ff84f508c2520c2f485ed21f255dc8d444f58f4e052404584f50f22470c2f489e121f2020ca5b90ec83ff018c52c81b1173e0c2407281ff0afe15f447e84610022464c00a8013232a51b422492a091fb43e4195815307ce17b48768fff050a23f49f241ff865620cc70581ff08c2520c82887c70bd217b487682b9235107fe195883301163d6c0cb864d0bd217b487685cb0ffa23f48d481ff14013d6e0a9832b254d382e8e185e9292643e4a3687c72922118418a94b701052e7e5cf875d1a46382a5cfce0b00c611840a98f5b173e43b415a82b305520f9c3ec870528093d6e03190e7061203947058461033e054c3da90ed280a2c4c14287050fb24cdc1f380c507d62b844a88ab69c17018c1848f5b0eba382c818877d28093d6e03181b11eb6459c18a82b505660aa461e9404a2cf2e7c2be824c973f20cc3e39493280913ce5b08b9f0036004c27992b09eb70c243af94048dff565456f43098c3a187c12640e58362018c419830901ca118404581530dfe1e4429391c3010617a487690f9296d1bfe19592570afe43e41f391ad055e43b2072c06310660c24aa6832b03622964873948320a21bfc705824d176e1df482190ed01ca51ea37fc32b0a8a1f0c87c946d0eb2410c15c93e4861306c403188331eb6553c1da88010fae0c24230808b02a61794876863d24ae540c3c886ff05660f9a7adc1b10096018c41985cb0ffe0c2421f8461011606d40cf812d0bd217b487680e711fa52dc12782b31eb50c263eb830920a30c5415482b307c10c26a4187d706121d747059031176e43b402e933aa063274c8c94e0b81161d7c3c84309a4ae15143e1857d20a2054c0a78f4b2326005400991951492093c2ef89888363018c41986d702ae01240d886090c3a187ca1283091c160ea4403826b0c660b943e44e0b80c6439c41986d702ae06c4304861d0c3e50940248a591c162704a9b870d15c22c4c55b8e5b14e1382e184861f0c3a1b5c873883320621ffc31987c90f963c2c705826706620ae4109503186121b5c3eb8e0b2a6e15148b387d720620fa414490428363018c41986d702ae01240d8830929460ea4a07826ca947018c0d88309011220cc36b81570092528c4e092992ab254daa51c06303620c24044808d10661b5c0ab804921ce528c3ff950f2a8a3c2caacc267057243b2aa2c63d0f91543e18486d7106653fe31e87caa9470c2436b87d71c1654dc2a2905122cf053c036843d2945382e044808d05c23c2c1f483e104ce053c2e641b180c620cc36b815703620cac1d4880722ce1184a418e0b281f08148765167811643b431e830f2a0506c603188330dae055c02490e70362118412685ed21da0c3c5db82af057210f4133916707c106c603186d71066022c0d88791281e18f4a56c7c10f920ad4876540f82a61b5c87388330ffe17b487687d7061e1f0c157843d07cd06c6031949300c606c403186d7281e0c3c876540f887e20cc7ad41b182a620cc36b815721ce520c08281a5036240c432087fea7ff0b643e4529780363b0252cca590c1250f27c6c7310cce3b8a52cc0630da220cc9ff8a59011a1184a41940f252e17a42f690ed0ea63e345db83b505520acca1a8800a81f1b4441985ed21da1d4c1878bb694b3018c9ff8a59281e52b42f485ed21da23f47c654ada52e1b448738833076a0934aa788010faa1f5caa2814f0ea62ecc2e689c507c218f492e529780961b4487388330b9655343ff87d50fae55140a7929712f22ecc09685cd138a0f844e0846105b219143e4540f8da220cc0ab8049049a0c2465a85ed06121b443a9806d2a6e081c785826694b355b4398949114b14ffe3688833011602240a995450ffe4ffc3c885ed0c7a1d4c3e053ffaada149c52c44af895e1332031c06320e91456824870480c7018c30e861f0a2a20dc31885e921da09349b1c30329394c2e1d881bf2abd4b5e0b98496a59b20dc1d894fea31f199c14290490e1141562e590630db61ffa28ad32b00c717ac9c5851500c641542f490ed25ae012ca8e918f26164b3296bc3af0daa0c341038ea3009209b2966d21b0fae1f5441b923b26820f8415489c52a1e1fdc349526da9b61a4429f806ca0ab))) (q (q (ReplayFast.packedGroup 6 0x25462018950a1231724ad2504f8ca20c746a081ef2a0939ce32886369cb303542ca4cf587e6396446b46879f3e1a1c38548698b92418a3afc3a9293118de19d87d1207918760628116887b0cec26e87cd1b450cee26e8221070e03cc8b68d4086131e1c870416f89de36aa083cbb11d82083403584cc820b36942588daa81d31e1c38540e5829a03a4082866f0ce219b4072815303460cea072c14d020e1b2c074883301ca1d7c18440e5829a1f7407481070d961344419861d10d205bc00880e505aa33f20b7c14d01d20414338866f2805041e0b7814d020a199433887d901d2186c30e883710d6012c98581070c6e0554abc80110186235421e46378ce219bc4ce416f829a0414336816e820b041430f80e8867702240418333132904160a687dd01d20cec3658105106a18da4bccbcd002518de2f1875f002618da3afc783061633f42a2863929390cee074861f020a25e4074814d19ea1f7430e875f0d8e0cec126475f8c3a25ec6d58e730c3a1d7c31b4e0b845e507a4bcd44901d104160748609029a1f7408286cb0bc625e41988bcd0026068c6738e0a9b9711245784979829a0414074861f0fba1b2c2f1897b12f241d400883cd01c925e63ee86cb0bc600543c1851d106613443e445e38ad215b435c41058bd60534818814d12f21b1c3679051020a03a43ee816f1b960cee859878705121c2c2f185232b060cea6e5c61f28ba00448c98a4923223eac7a5801d0eba413c8484d3585ba0b8479b49959b960fa24bcc14d020a03a43ee861f1b5625ec31b816f0ebf1e1c144870b01ca148c02046378c3e517400890748a3b0b6c16b86ba89a318cc31b87fe879b0b7417086ba82df511c074410581d205343ee808d283e15a42b686b90d9e45bc3ed40e9829a041433786710cda03a4365883302de0f343c082e882df20cc3ee86cb0ffe16fc33686710cde05bcad484ef007e26545dd86bc81d30534082866d0cca19c433787d909a220dc43580e9079b56a44ce40e9829a022c1e6808702aa55e42f688d500965474074950889a30534082866d0cca17ac96e86710cde1f7426895a9201a0214041801d131a25244ca878d1432482c9b786cf12ea35947a544d1829a0414338866f02df022c046808708c2520a082c14d020a05bc36588330f0215f4a56416fa37205ba1e6c4ed0f7505be0a6810502de17ac3ee83cd0d8e1d440a4851d249e1f6a1e6c5eb029a0414828808d01161f746608da50bca17a4876815512f2021c91d84e9096e08bc3ee821702121f6c8e1831b1626012426882070d261c3415a880b04da269c1bb8d7f1a6a2c120b7c78529c643b2082c14d0fba05bc365875f020a006c5e6801302a6467a082c14d0fba05bc365875f2b5241d487692ab079a12c408252ab90661b2c3ee8305254e33f2082c14d0fba05bc365875f2b5248ec41986b91b561afc3ae878302a61f6c8b787ff02ae19040828d2303494a9e31e87fe8ebf1dec87681b1850a1cdc382416fa37217ac0d8814d02de1b1c3a886cf0fba4144108875f21da511420a931502a64a9a91dd2670f751d7e2f5814d036205bc36786c720a208443a892dd24763d6c29392a707ba43b440582bd135a0bac42b875f23f22b0c5768aab0702240a3afc80b1352377c3af879ca54f1f74ad494190d9e1b1c82882110bd61d442f284b121da517c13e937d07c948ee2f5814d03621b1c96e86cf07d63d6c1ea85e50a0e149c40789a91bbe258c3af881f23f21e749708ba728553d6e5d4814c82df06c42f5814d0fba3d6c82895a9008212ac25885e921da0f342f2808912f605bca6d8751254e20dca22921b24760842953c14d0fba1aec950c75d24c7207c903c44915c1470e1d9951082df09f404490510fba0b5c1158ec10ea2084415e816f0fb51d7e3af8992942b2bfc3b08afc8ebf206ca21452795e2112427a41b1829a40c40a6875f0d8e17ac3ee85e921da02840d88a150a4e1e1c1264a15a96e004402e90b28a4f28542918a10836343b4033814d20a2022429381b1010646cc0cb833301d24bbc2e5864c8ebf17ac0a687dd0bd243b48e1897b29061d7c83a873d0a4600543c38a10a38705343ee8527284e020a129c06904a546e619892af029946b614083e6a2cf0234862c08b08c125ee6d58ca312f61aea83ac03f00821afa28ec4e90a3941461958ba8a0630cc49574e35802a004c71a4f7b863a2af23afd4830ebe42cc00a80130082397a7adc6bf0d720b943c64e739cc21e1c0094e5fa4c6392271bcb0f0ec22c32705c6bb045a076ca14920a9b571afc78586b89b4b159c2b286b899831aec2b586be939b13744e64b9f8bd23bca3dad4f715f5055e41986d702ad053603187df0c3616fc0a688371ce2561a0a6c0630c3605345cf87df0c3616fc2d887bb10661ffc40191170da21b5c87685e52606561c08f864d0afa1ed43df84b325561f6a5cfc0630c3605342f5938b0c3617ac3dd84d3222e17b4876918f11fa36ac9b94a59aa460f9a4a1c943152921a64e093ff08c112be43484ae9403196437948fd90d22bc227ad3f9169113ce4a78dae867752a419d8331010912be9c68ae8887b4314a5441ff9b4a10f20d8c61f0ebd03961998cc080c741d403180e503fe0cac46a8413074a0d5c25784f30092548c1f38fff0dae06c2279cea3259a1b5c02544afa372) (ReplayFast.packedGroup 6 0x2624777929f28ad3bbe5b5841302b243ac034816d19b214949908fff0e621c0a5c7cff90b2915a62b495868ecb03d45c786a90d4e1d9477752a182fa181a01ec0ff01fa25e401e45ab8fc216ac0d08daa9b171f7c6c55257865a160493395c09ebb3d747314e9f8fba199474f91dfa3be1afa921c7d70faa0e848fd51a988521d0c05a47f18fbe3a8c0df93d72616022c3f841c18c9a05dc0e0476d8a1a1db43785013863a2dbc43a86d906da162c2c49012a33f01740be86730a8e12b4a34806ca0db132402e86969a0f0e84a4c428d9bae341ca2d8e1309920a3281cc60d194940860d081329f1f3f9475187dd0db533f6810903893e30fc4a0f44d1a41a2c821a6c66f095641ba1a3c0ad1d090a6e86387dd0d9620cc6af829b003619bc83784b1068e1dec35d822f079a1c2a1a3c7a90d961f7441987ff0b8a303caa68bcf068e03945668b13267a2c3458490f71f1e34f21a3c7dd0d96303c41987a90ffe17141a38d5f0536006c337906f09a60064aa68bcf1c5613441a6875d0d7608bc28e85450f86410c8d489f089a31ea441986cb2a9a1f746078d5f0ffe171414d801b0cde38ac1a3801910020ddc5e792630eba1aec10b822f0a3a15143e1875920860aec8d493e5270e0c6c81b95d6868f0a6c3ee86cb1066357c00d88010ffe17143d48bcf068e0d44107950705724a843e1434d903e50ac224949285371f7436587a91066357c5e78c0f09a20a6c67e875d10020d1c1a68fff20da207a8a9c3e707c2066c4e0506d887e0f849c34cfd8d721af4338822f22a60b5c15c87c289a313bc921808d24ad0a6e36587dd10661ffc2e28d5f2a9a2f3c77695d520de1f6414d84d10eba1e0c67e8d23132933f6a91835b00ba41b2268c6bd045e0b5c17182dd0a8a512a14dd0c70fba1b2c41995d50ffe17145e7829b267e2b3214dc6cb0fba20cc3ff85c5159a1ea43ee86cb181e20cc6af87ff0b8a3bb45e7954d10020ddca5f813720de193caed829b0d7a08bc04682d719fa13448cf8e2b9c562c1214dc75d0535576e9c383250fa6237caed95d6a97f4e1ca5f95db842e1af4aecc75d27954e1e2279386a97f575c46b8c4911c652fc5698add1a7a2b5aaebce7b268a0dcaaeac32d255d573e5918b2d0e2a2c9aa2fca39162941b61ad9321083615fcacb4bcd88922b923d4c6cb0fba1994836801b04063c045e6945f0f521ffc2e28bb0979b20cc33286cb20da080c19695710fba2f3400d8bcf17623b5492184ef24af1e0492b506d90661994ae787dd0d96357c8368801095633dc1a38ba8aba7274c57255d18c1a2092ae7c6650d961f7483a832f2ae2572c419906d248613bcae6822f1981573628e8cfca0db1994836945ea8331f74a2f87812831572e36595c98fba303aae3c6230b7e16c2996d32d0b29571636b8c00a25740bc89583e29c9f186c72755c39016203c2988161081957060d085acab7720a4add55bf91f235fc6f98ee72b1d56de2dd95b7016d46b619891acab6f56dc7fc55bda71e01b27fcc5bb0fbe3fe2addc5bb0fbe3b5440188690daa1b3c1d480b72b6e3fe67fc8c7eab6f56dcadcc08b03422de491955b78206006430184ce816f1f7c2ca80e3016e00649eacc7f27aa16ca72cc5c91cb1453e390914eab6b1d0470755b38442457aad8c5c51bb156be0f7871f204156b626b84db16c5043e18e894b12a62dbc45a88d322be090c0878340ab5720642108e0e8cc3198449b4f9388063e4a916c05d24594b8e235846d05da4b8aad4c7d9096d569e53c8b2896ef2d1c59e8b771685565666d806cab1748e4a68806cab07092435f557ba47249dc0365579872e0c8c0648340aaef158c2b6864caad703841d585c902ee04d2aafc42910562062aacc829103255162ff800aaa8316c407f8e349a7f1f7469f553786560d5c87d80e1057201b24ddc4030892344c91a89bb135954cea978e00851b199c82486970416080c146951d8a7a01b20c2c6651201060e0c2818306dd544622b80f70db1543e1c18a92945b1cdc51687c2aa130ad415d8492aa0b082c34952f5802a4bd2a22c6c9205144c62099131288a0f82a7bc71b0e3a21824c4c0150022004c4c454e395360e7c54054b7835a11baa56c2f7043a3dc423749c3926e270c1b654a38cca49faa49c65315cd52469a493e4a91b12c427749f1960a2b3472d89f121ed520e44d85a2a8db1d1c3e2407d962601f4587545f8cca1b1435c4e35802238d20edc1db045d51761108244a893194c849544786fe2b0aa22c2ab051d50a610483a706a9471633291c4a84b2ecc103806ca8432e4c979541f87de2deaa0cc6c70cca36aa21dd133159905d62478495243648e415d81750875503e1f68efc98a32c145878af318a22c2aa01c3110f854ffe08c8a3ea7f3235c8af52f1948e3f3c52151fd80ba47f2657cb37195e2cfa5a6d2f1169a2b129d6c37f071629f29c6c20704c94e265a28653166d4df65608ac31c762b1a804d00927114cee1058f04a65f0c3c102826ca60701241334db5809604aa5e2d3391b6a2f12966c66b04021a4a95dcb3916362bf49d68aa8a5632cdc5639077155d4aae5a48aaf1aca2bc2927c68b02913f5e3878fd70fcd48ee56e930915e10c0e20a8303091929460d98a50a4172d0c59a87151695470e1159270a3730cac990841b05560f9a870c38d14f5)) (q (ReplayFast.packedGroup 6 0x11e4c78b6f04420e244cb8b910d4a1f3c1b8836d031a196c3548fa1193231645c680f301ea40ec41e8047184916a636486650d7d0c6615a83188b3f56d4ad544df802a004c0088a49238e26540ac8067083a397201dc5db0a62202a00ec03b2326112400e43678b0618342ea859f0946144a00ec367131218cc7d589b518f6093401d91930026005400880411cce207c3ae92351492137c00e8a190ec61f548ca90bf133e118463391db2936250226fc03b232618cc7d589b51322312400a80130022137c62d894489bf00ec8c989b518f6005400980110c663eac91a8a4906ce2624a4284df18ce16a226fc8210c12004c00a8011008240044cf84df0b5d0d9e67789291fba4bd41b3919499df00ec2249192982b06ac8b04633936a263c5b78997172209347a4803b23260054009801111e6027c0188385089218cc8ca8c1525ea431c524831d21aa1b6440f87750d3a1a842f58e8b2026319c84683690b163a1260ac00d232518ce01d919308920054009801106ce00743198c151252262260ac015002600448c984490082399c33690bf1777267c63385eb128118ce5dd91928b5343b44a043678026005400880411cce1b345e886bc84270aa4133403b802600540088367133e30541b3899f049a3d2410991951a7e4bd441c8313002a004c008803b2002182431985a919de26041c5881d1b8620843ae8989087e46ac7c884931b523eaa360c5b91c2518ce1b3899f002a004c00884df06ce267c00a80130022384a109cd3f25ea20e41898367133e004c00a8011008200ec8008e670d9a4a143f086c11cbe099c1d08665042638d415c86330f9534fe1b3899f002a004c0088d3f232a1f8450c8c4d002a004c0088c149a7f0d9c4cf8015002600446528609182b51c426fc5b913390d9e2cb8013002a00440208e6709be0d9c4a089b5132217ac7d58c150d921af43ae933c982b004c00a80110082399c4a48c1516a24dbc4c44c15849a3d2400a8013002226f25a8c6cd217926f600e89b9129126d612687e71e910d9e3068583049a3d24009801500220104479809f0062399c3f38991131e32645ef8c67103a427c0c6875d05a61af45af86c906ce252226fc987049a3d248ca84df1d161d9688790aa89bf261c8ca84dd049a3d2400a8013002200ec733802b0fce265c4c78b9116de326426f92f5062609ac1d083ad1492260472a80f312e6206c71444df9e721374479809f00621d8c6528e2909be185c3b2498d863e488a4a3cdeb0d5111161b8837306520c9c222424d931a267c0098011002a251c00e89b5143243ac12649b58fba46544c6899f0026004400a8947003a26f481c89b4937b46544c6899f0026004400a8947003a053481c8e8a931b16fc00a87df0022004c02090010b5e1824a118947930e00540098011182a26044c68157128d26361268c15130217240088013002a4cfc4cf8041131a5304a0c919509ba1b444de91930892088469f94cb1a8225144af88df21aa29245a884cb26b934fe110838109ba0054009801111e6027c018864f0f9a1f3c32e86590cb6353c4c488db11ba1cc462c8b9111361a4c35485a3116e078c78e9562982b004c00a801100822634a609419232a093499f899f137a464c6e78f4b0c6f18dc3e6903c931b00440098015049a4cfc4cf89bd232630544c08dcf1e9639cc8ca87dd137a464c0088013002a093499f899f182a26046e78f4b1ce6465436580f300823bb44c493e5131a209c69f874907694f964de919305361c545388a48a67f1f7ca0f4dcf849a26f48c98015002600449f2898d0be23a2c2c1860d1b9e4cfa9f2c6d7049a26f48c988330b8a201c1d48a4924130c74a994c15906600440098015049a17249f2899f0cee26f48c9803b0122465426e953f1e9628141c0904f149126f673380150026004401d8c151e9620d4a258a49053626f43688987129248244cf87df283e0932904d1950ca2088400a801300221374656895d113642ac4a0814d2412260419d87d11b4526f673380150026004401d8c15289629241d2829b232a3d2c41a8bcf100e1f543ef899f28d2261c26e82211d1642ac4978b91195a29d435494c113121d74398956d0e0626f429d54698b8a053260ac6d71829512e0098015002226747a5944b0fba1f7c8ca899f130e0dec41a84dd28ae26041d885c9100e413c36894c0a8af08841bd831d01e610f46b9915ea8973d2c18e8835002a004c008941f1d0e267c4c089870b8a1ffc04886d1232a2524328833aa83f16ec70953e58fbe384a927c1ef19f91b0636087e10d7d37862cb8013002a00440208e671bc21af43f14de1a49e1a2c4de436781ea0d9c6f04d9780ce0a148f3486f905e365a010c0150022004c1bf899f0fca1f8c3ae80411cce1af43f48991131e2dbca888021128a0c742458c990d3623cc01894c10d8a1b2400e8f4b130e1d9c3b08b5f00f6262443c93d713121f3464890ed1d16319c306909f0892358c7c480f5232621bc7c88f5f1f56448406753d78faa470639e91c080430c74245875d0022005400980411cce1af434d88f3013e00c46e0844f14d215742cd8e7b01ea2d7c03d89371152073c796822729821b14010533fa1ce251299ec99f0022004c00a929f933a43ae40e860d13693bbe3f0919508260f843ea801500221d743b1876b25ea) (ReplayFast.packedGroup 6 0x431c2cf91a110521ccc2ff86010bd6206470782b3055a156c3be877f00220ddc2cf8f91033a1f543fb870908ba1f2c292862d0c8a24dc00c88d702b60694075958e833b20a439985ff0c0217ac40c8e0f05660ab42ad877d0efe1dec1bb86c12a061ff40ce87090a4a006400d9326833b20a439985ff0c0217ac40c8e0f05660ab42ad877d0efe1b0400883eb033a031462b833e833b19cc33a80211f2206746ee81b52706065499b46c190521eb4953455b8e0e2dfc3e384b50afa149226fd53b161d12962678594885f0d5c7ff8a58803b20a400e428f98ce2ca20eacb0720722c3a05ac7df0b6101060708b6c803b0074020809f8be2039200ec41f1032152c00e832b002e027c244806d205602e48ff409f80ce05ec8604041883e20642a5801d06563ae41578e1100da52440bd81d5218100c61958159295211846384021810e0214041824c803b0cac20f881917a61d343a781712692080c7204015885e2062009ce651611004600884490d8100461268f49016a3eac3f38991191600747a5828f00422624018937b2982027c25291950cca004c00a80110082397c3629314813f12948ca87e1267900c60108989051e09347a480b51f561f9c4c88c8b094a465400e8f4b0026005400880411cce1d743b086bd25ea1b149bd89488043008440e86090062027c71a899e813f004c008801500424a7a018c021103e10fc49d9193094a465400a801300221f5c3f0899f21922e7c4a04021894a4654336801d1e9609347a4828f072a02d47d587e7131e32645b7899119223124009801500220104479809f0062399c3ae8e49217e267ca88831d0916137c0109083203a07bc890834116f621847a28b5f10f6156c72a80ce8043007414783370eba12948ca866d0026005400880411c921f5c49d824d1e921f9c73390bf09be208421f8e23138a0c744cf9193132253040108937133a160c6f089410d2e1cec77944df849a3d243f3898f16de00747a58395063a122c4cf951113220054009801111e6027c018881b0aba1b645af80f50b3624dc7968020851f24ec12684a5232a0074009801500220104733828f103e20843ae86090d7a48f44cf8c671282137c4c4878d201a46423c6c7d521da06c49eb86e089bf09347a480b51f561f9c14784a5232a207c3ae8013002a00440208e670d7a26446248929128a4bd2147d193127629242098015238e09347a480b51f561f9c4c884a5232a004c008843f09be1d744c387d50fc21abc1f0899f2192250490089890f1a0a3cab98980930f02d47d584df002a24ec8e38987120e02d47d5824d1e92137c25291950026005400889870ef626f24c3c011002600541268f490fce264462484a5232a007402089890f1a261c83789458d8a25124c3c989049a3d243f38991094a465400a8013002219944c0d36f1291137e0088013002a09347a480b51f561f9c4c88c49094a465402084df232249ec80689459bc6252226fc4a5232a004c00a8011149210fc8c9893b0826471c1268f490fce263c64c87e116d60f844cf894509be053c2f39130928b005400891c714920a149008e8b02b2427c03480f30f7a260249dc015002600444a2844f0d8300540088013094a465440f88210eba182491e899f0c1a25042f3899c816b1b048c980b51f222622433c341067a059c1539060816b219c008801500261b048c9881f089e251420c80b5134a530205ac01d1e9609347a48011002a004c49d8a491d262644645865320ee374438680b525e9219e008801500261b048c9886713121d8497a8d0f1339219e3608f9123251b060088013002a12948ca844913a61d744108609247a2eea319c0430af112961268f49003a3d2c252919307361fbc4c78b6f132e2e440098015002223cc04f80310442112490883731a9e1f3c1948ccd0ab2207c353818f0eee2d7c31988408cbb0e241108eae894b004c00a8011133a09347a4801d1e961f9c4c78b6f132e2e4400a8013002223cc04f8031071208842ac84a50f9e0c741928329064e360452489450eee4af44c0865d108a372422b80ef06e51976252824d1e9200747a582210fce265c5c887cf0d4e18ce26b8986894b09347a4801d1e961f9c4cb8b91131e08842ac8389094a2dbc4c8801500260044479809f006224dc9ab908d06e2197432d8455089e25143198dc9108a03b43608981257a29222acccbd0eea156435446c1933e00747a5824d1e921f9c00a801100264d5c2278945087e263c5b7822107120dc44c88c910082400407680a513020cfc67585bd07d61f5ca3883e302e2393a319d08d208e3ce46e444a5849a3d2400e8f4b0fce263c5b7899717221f343608633094a3502360c7d1003a3d2c1268f49015e0e246c146338d821f5c3ea824d1e9200747a587e7132e2e444c7863313121f445b7869b002a004c00888f3013e00c44da881d197a20843ae8777087e1f8c1c4908d1b8237244a288451c463bbc1378867149126d61268f49003a3d2c3f38997172226563e887cd1b02206c9ab46c18f9a09347a4801d1e961f9c4cb8b91002a004c00888f3013e1b044cf8f390b0e16144ca86170b324f724cac24d0022004c00a86c1133e16142c38f49003a3d2c3f38f39132e2e443e688f3013e20844c384dd1c321a9c0c68ec28d83004c00a80110d8118ce00e8a751e95)))) (q (q (ReplayFast.packedGroup 6 0x43e41a785470b29392617b823e9c83180c21141318b920eac06f81308bc71f7c27685e3246538d618e8ac28ff31b3c36b87f91c6a38feaa2845c9c6b17140a685cb0b2e232c8e84e2995fe2c0c57c8a7915f511861f383e103361182710c53d239d384e1f1934102e201b2705ca79255a32b26fcc66519ee1a4c2a490f49bd7199c94187311f1a06c43818705002238fcab2817b236511463bb8451103d084e32d8ec483f307e410993949bc319bc2758dcfa6ee18842d54b55899e2d5404143df80d60a0487c83de8b5740542d593769b071a4c348820b099601b237bc7e10cca06146eb86f699db1d845474cdd9c160042528c2b9041d27862f18daa89a31b2426846f7a4ae337235bd26709da0044209845b02a231c22c7c66d0a7e473c6f542578fba04ae41b8c36820b04143678ea2820b00fc02081050e1a0fac588907b162500fe1d0812b01a600fc041832d244900fe0828741209200fc15c950c807f00fc082874120920e8412b86b10d6e0994186950c84af0e84409803f025619b412b86bb06aa12c4274801b0cda04141d0832b0e1627547108ced0b1e0c1c89a4257807e12c400d822b22e60cac710403f8256034c02081050e824124ac0866d0742095c3c286f710261b0c114803f0a3e56a41aa42578256034c02081050e824124ac0866d0742095c37b88130d721b0c367822b045200fc528801113c2116c5898a571436275c5878b11160e2b3490e87e690271f5c1aa46f7857207ec3ad80830a7e12da12bc12b01a6010408287412092560433683a10eba1bdc3c3801104ae1f5c25b835503f6020a12bc66d0742095c1aa95a926a9095e0d9866d0742020412c95828493116c1f0412b837e0e8408287412af614fc1ae91ed297601043368813060e096412482570d763304095875d0df200440cf819907ca33e2409c3a1091a535c409835699db476416f8bb588b60042409c43f0cda0cac8ec93528f7b2cb43068b208e8301a4033842701b64a343ad4105874210a46768dcf176a1cfc5b687410372360c06d87bd06ba535c195832f0106204c24b8491060e096412b8cd70209373e214882f290e32225dac83117692946115825114a200425dacced08520e846e786c9176a3784195854b2af601b41868497091e048c0d992cf1946336a6f0cdcf074233b4214835504b241e26e7cced1b9e0ae410492289b9f10a41d0835d01b6152c036830d04da048c24b4ced88520e846e7832f19da0d5406b82b92499373e1d08dcf23da383a6e7c041249533763f0832d24ce16ca3aac38b15211ad60d18df8820b19b400881052095134633291fa808301042a5808684d31d845a340858d9a0c4c132408381060212043c3a11cae48e4ade404187421f643eb832d065e010483a8269010e13442648549208655ec06f834b1bc113462a58087008209a46ea875120860e84abd806d01be01249974087808209a43eb832f065a1f6483a83a11a1e021c6ea8bb50a961d54abd82b901be33743aa4087874213242a48bb50eaa55ec15c80df1bc101061d086cd0d92021c2a484d100822ed4abd80df220101060208dce89a31b242a484cf0d9a1d4486c8a291b9e1acc06f804919b5021e2a584d0810b021c04280108b1f1b24366875107421ad43588263060e436a268c6c90d9a13442fd875089a348e4367832f06560cb43eb83a10e1a373c07080df16da01b4024830d19b608ac35a803f13c256a428f80110b1e06dc246843f034616b426887e716562b6c58f8ddd8c1a3702268c9911892202c26842699b9e0d2c19687d701c22db406f80d90cda0e8483a8de104d237726f5c6f70d7137862a48ddd80da33760248cdc84d31f5c336830900d614fc86d84b70d6e01241344dcf8cda373c6f587d7061237742a58de09bd70e8402e83569bc30e848f6934326661d6c3bd90da9bbb0e848f68e109b9f17ec36486cd074247b4a864d8380d2002c97c4d3f8ef619b439a87c50a721c0a67accf51d5d09861f5826099df1cd42bf87c098d3486c22d849298af172c4f447818f061e040084c55952e39f41108cbe984b315429081710f0a19b44d189d5298e2db4a864bd398922d7c8418b7a978b19b47fd42a985520c5a5ddc991126a447a5cfc62300212e4e5b78dc10b3629a252ccc2f14d129366b9909e949345f450cc20523b9092e53a8b930cb9038e0f4800521760cf40b38e8c80431f5c36a894d07522acc1bb95a506361f646ec8af104962b8c0108ac9270e2934791402186660cc401080e315c1092e3eb894d07521b546ec8af114925694540837715da03cc52c8333066228640108f191f0212ac1258cf694b32acc18d87d91592563c46b8a4d989232445e24a498fae56945248a4d1e322b8c9e58a19943243245724a4d8fae1eec2d986230b01038e26480e294931f5c3ec86cf0d721d7440f93cb103a18249bb8ae321922f3450cc5e701c926f601a803722bd26d63eb8802933f20741698820933b1b2c36781de93130eb463449878b063cf24c0c62302052526ad589458c021d324a0c60d149924eeaa680df27d64772479c6910a8e2fe23c6c79708e11b062df8dd888bb1804244419d98ce2ae20adc8290e6617fc3008e0f0bd6206415982ad0ab61dfc3be8011033a056c86391d2833b17ac2fd8e2b0fbe16fc31195c70d8206546ee415b9052) (q (ReplayFast.packedGroup 6 0x209c5848af3153e2b843288ec5160a362c55b8f651aa13b1626e94cb21ce2b325cec7490566026c00586cb0dae09549948d0f16122bcc54f8b050ca213746a0895721ce3e4486391a123c91d2600586cb1616343c00586cb16161d242efc5df05651d2600586cb16160acc6fd86d7009609545028d2902b50ace5ce800b0d96209c159874916152e762fd82b3003a026c00586d704aa2c2454f8a85159a51fc32883870f122e82159c09b00161b2c36b8ec5056634345798a9f16162a1455b944d28fe19441c98043063a2e72159c09b1bf6002c36582551db22afc58595b71a520aca76cd1a11d8a026c00586d70ca23bd45798a9f150a2adca26947f07263b6277ac00b0d960954adb8ec50ca2468404d86d71dea2a74550905714f53bd600586cb04aa56dc76286512342026c1108ef515ea2ad454180f306f640dc1b84ef580161b2c12a95b71d8a19448d08ef514fa3ce619d8ab89deb002c36582552b6e3b1432891a1013637ec0f782b306f63bd4544860d150d3bd61108ed980862e72762c00b0d961b5c12a8abd154a2be45978b09151656dca2b8b169c8311045d04bad96462a8c5928ae515760c7411083811eca353a04dc00b0d9617ec5858af304aa2c2436b88271c822b845d6944d074a10a404d88189c832a7c3e887cd1d8a236c7b28b91156e3ce46c04bad8bf6002c36b86cb1bf62c2ca3f89d715e609545848a9f1c56209c7388a85070e010c12188ad19162eb477a955f156d2eb66fd85fb160e286c52b800b0dae2a7c12a8b0903de0e4c3658b0b15e61f443e687931012322c6488d8d0d020cf41a084bf1dea0a9c0668bad159a1f443e68edd10c23b8410d8ed89ac30dec82745df8b92095441387df1b16200c0ad860918fe16b408e85950c063be22adcae3162e2bd45508b19159e381c7b28749157112163e887cd0b062bdc5518a8906762c92159c15b1a1e002c365831d02b61b5c12a90e71f2235c48f2895722064aec2428b0a82b737ec00586cb0dae0954413815b157a2a945738b2f0bbe11245988733103220940be875d1c1e17fc15682b30ab5056e00586cb02b62ba4873959882b7002c36b815b1ac2333454d822106f63abc5648d0d15c1358600586d7152e2acc7038cc3a1ce2ac20adc65100161b2c72087df0dae209c46d8b9119864fa40ad91a69987209c12a800b0dae1b2c7208cc32102236c5c88c5911ae322c3288a9b044235040f7837b1ac2090a840c6510fbe002c36b88271eca1124412876b1552056e2df815b10053d9646d8b9118b2235c6458651044235040f7928f1ac313e45f44cc395f22ad454e8adf15f60c740f7837b044211246a78cc311ae1c346488d61103139062fd8e40939b160c4e64e41a1ce095400586d70d9637ec7158e40931b2be455a8acb153a2b7c4c68afa9c832c245668a9f16162adc4c68ae09bf7002c36585f1029934364138e411a193406572844315a12fe60ce8aba923b2aa454e92bf1541030e06180828017002c3a582550e6634022a1c7dd063a2afa242c44f2601002e2ff84850fbe1f742a18827103205f412a806d0016302421182ad056e0acc9c391a10f961f0c5db875d0bf617ac31e8e2b100e0ddc48e8bf9104a342469486510fa624dc46f895728c651dc9d54d29963218345924d099eca2c8a5fcc1572605247616b82350f22006c6944485904e20640be84848a87209c40c817d0faa12163ff85ff00da0acca7f4255904e1b443a1891d17f21f54400881902fa0acc242806d0a8e150c6fd82552b2d2fe63a186d1104e23ca48ec7430da2209c3e5891d0e861b4441387cb0faa4a9a48ecd0917f10b5e17282d70f8515562aa8277117e247403d861321353f2e7e5897682ef05dc8f85075837e20e424b506f8a960ae412787530eb141a68d491eb1911418655487151549412e26486969c27152c02e8e12a07b40e4551500d9c1e10ac8db5001a3be1ae27fdc3a721013ede3ae8b7e9f57117402e95589a6703cc1c38d331ac53e3633283a90412511413682b5041241a27c0c4eb29453d2e00d866b2a711ede36a8d5e813710a4644874b0f6e4b5c04d4dc78cca371a7a4c3150f893d16196832f01053ce63b190c7161d3c763c4892881af035c0414ef38e9e541274fc6651d823a7c08384e925f93bbe1d585cb22d53b1654f947f2ab93b0e3ef945a9d53199c3988ea882e705cc75cc491092e0b6418b4ea18d9e5632746c6c724d90cce19980829133520c44c4e8b803619c47504e75a196159c3824e738cce3dd44838ec1066613240414e678232046c05280d09ccb330435f8ea125fa4a5a3bfc77d0efe004272fcfb7101539763288657044d395e6338b1c9c9f2acc6f38ab89c7328e45388ae4897b210425e8b7a99870c746c68cc3170d309619583e697430c9481b8e7a94a31c142b387088ad31e1471c4031865600c4612866d175100c62b487df0656023414494a907c20b9c807803106b60d5c7ba87db1742083c52886730b7601ac73a80e50a492e86046832b1eea1f6c2d9820f14a219cc5d0806b0a4a39d2018c32b2952403c04480b902da548c018861b18fd30962b487df065611847ff828b06b61f6c339808301720f8c862801109661ad22b4c7df0656235420983a51ffe0d5c1f0824907ce116400880b902da548c80781590b7616cc6128568869f) (ReplayFast.packedGroup 6 0x207a0bbc177140a10fc5cb874f209220dc0de87890e7a1cec39886672436392c2498ec1062e422416a853b0e1505de502843f172e4d1c39e90490e761ce43988177243606f4a32831705aa43420bbc43f106e4a840de8eb928ca1ff418b808d277205da5cbc731140a55fa5aad0c915c5205679394bd102a2cec5618aab04423a8240ad57d14e203ac4108609103e31fc40a4b53a766168468c9542930f31dc54083871535078610181e08fe3375c67f80828e9f1fc43338987268e1cc4761874f179a4c1c30692148e9f1d3c5fb8ae91a5233323f8c667130e0cacab8873b21f2412439883a511aa52cc3f84987930e28162fe9048930f1cc4aa5494196922c8459f9039165920563b18d288fe320dc098c497026212423a7ce5716510cce3b193ca865f33547e940d79b5a035c1ab428f86620cca130d26124f504c616c924481ef0e244cb898f008e2e445b78c9923ee350407b87cd0f9e411c79d848b1b91037658780dd0bce2ca2094c60d260d037606e81310b922bb42248e5708922b0c1bc831d0fbe3c8c6248d130bf62d2206ecfe51d461f7c58e826101ba12e457f828f16760cbc594814902521c345998751219a1d745cb432f8fbe2c740988ac304c2037418e828f167617242c1832f0ca22ccc36a85f180960d4e3ef83b10fe10cbe57f8b3b0fbe2c7426e87d51e7a24dc3ae936712ae38d46a086d5155509860988ac3063a2bfc1478b3b10564ca468185f1163a2d049b38b290b06546a06ecaff051e2cec1308b490be22ca406e882b2652340c58e8b4109ba160c12ec659128103762e48261169209740258e59051e0cbc4c380dd1052201c40186db0faa1d343a7869706a62062197c25d02622b0c147832f11ae324440a432f95da2aac59d8221065d20561308b4902622b0c12e8aab06f60c742e48a350b2a031419f834124aa078c0f78ad916661d3c3a687fb0d3109862e48ecd04c11fc60df930b20421fc2130c5c9102a04c4561895115da3a1c1d889b51ce20974555837b00960c749e28f8b261609843f8498793a2417a40ac25d155604c45619057106e2bb2197d1f921a909762e48a350b2a031419785fb04ba2d22197c5c90daa56943ea94db249a1a4212ec1311586261c4a88aec8263172406f8595021204c406f83ab0b920a3c25c832f0fae0cb44da8c010106151c12e835d07d620548cf8b491682354c4a68b3284bb081412e956b00d90cbe06f83ab22fa41145a98205010613140be806c8263172400b8019065e3964a3082090a8e2d52084c0df07561724025956b1b4204c40ca8e0b226a0424502832f09964114a928358a26b44d46c54e0b82620eac2e48da1032a39649398108930f261c7054e359f3e46424c3c3b1051e2cec599865115fe17244158c052652340c2f88b1d26ce48ac5948e35130d382e1478e0b106e24ec82a4e0b96920a3c59d8b330ca22bfc561831d1fca1f7c58e84dd0bce2ca4306858318ce24dc49589570b4e0dac70550cd829228a48665191945243343814ecf863a19441bd8ecea2e7088445688d712ae08fc846942f0ab23ac27ecc22106f63f62750d52f21a918161c0831d232112263028488851f0a3c41b8b0f15da3a8458e85e71bce2ca2147cea122e63aac599919306ee0ecc1d591f915da2b0c18e8aab03de244c5a48b1d278a027c14751938fba31ba8c8c1ef122545ce3ee8e87161d458618e81ef1e413aae3ee8bd72a7a1b1c33285c910a63a7e74f8eab1cc944fe3ee913e81fb03f49244ea18b861f747508915218a012c58791358756170c3238da09d4344d475085c3076245ac7c78b0e997332e419e513595da45842e187dd1d4220149e290312176509c9339134a17742ec35680fd202945865618aed06f20c742e187dd07662aac8b0866521762ccc07e81ef0b66244c3568dd91691458657683b30b861f749e2936b09d644d666785ac922748d42018912a26313ac2d5511f90661b6a87ac5bb1c1a02dc3ef85bb2b8943ce6e18bfb0c12134c9194f479e8e1a0a536c7d914da42ea875c7810d79357e2f38d5ea1cb17241d984c0a1b70ecc86d4d5f9abe0ecc0a690db8b9613026afc14d0fba436c4ee814d1abe436c36795c8a1c32f448e44d5f9abe03942f591a115c22c4c5828a852a662ada86dd0db01ca2b845668e371ab1436e41b886b0299369e5b28403299a369a6afc14d218a1f74367863f1abd43663ec82b3865a0aca862c7dd21e542f63ed81d7176142ee33786710105384633887da96a70ea45a9443389d6338a1a9c179056e0d4c219474f9c221d3c872509b90522522840c00d16490b8e1718232a0af0c744ddc38d1375326e18e84491935413e1c68b67080656bc4d3503f906e39c277ac08b036e188c8f84437906610da76cd31d15e137ee7898f330806493a686c8f71d492eb65d68a8121c229f25d6cbad07260e3c54d4bad95660e6454b4b9d94fa077c53f44378ffe10dc401498d8fbe1b02413c6d50cd649e23a4d4cd2a5a2aca2efc6d52b1a0124aab455b8fbe1b5436042b3865e499c80042558d9620cc2df829b2a9d056e28692168137137481f8d188017026c00586d700961b2c12a82b3173a1d2468685df140a26345ce874900161b5c12a804b0566177c502815b0d9634346fd88270ab618345d64ec58c1a2a8a3a4cb9d0e920acc00586d704aa))) (q (q (ReplayFast.packedGroup 6 0x2abc8f6837b158d47b655791df0712482c0848b12a3d747ac557838115e147ae83091eb07022b9a8f5d0610e2a0e0457551e5ab262af28efd1df155e0e1c54a51dfa0c20e1c8edca8f0e2a2a2a8ecc8392472124424781bd23570c440364199a356066400b51ab817a06640ac4cbd8b7213b42d649c9997a1dd44e4519d830e06ba8abc37f063a42325f5c77517d538fe1bf8dd98816347a65cc6cd237d27a63099156931306fc41c898891db063441048eb905238fa244c5cb1bb10cce1998acc888f17144f44333866623b436387dd2b62111c5588add11d62b242448cb914fd23b64758ac9091229fc2238ab111da2b7465cd2091be635547738ace91db0ccc47686cf18071f74ad848ed95a6122422388eb06661f748ce83b511da171460148ed91d62b242448a7f088e2ac456e88ed134e272c5258a0f20062b2a476c8eb1592111c5588d1315b923ae2448a7f088e2ac4199846519722024005882b0bd6340c56c886b15a22b5c5658a9900860e4c8d58ad3233a37444a5895311fe22d44698243048e0bcc55883931396292c50791a104320cf41a080cd0192103c47588f111da222441e88651dc2142480351ab86661f748d54cb986661f7465c91ab8d8e310e2e28c429973111c5588add091229fc19987dd15a632e456c86cb106a27744008ed515962a648ce83772342010c9a28c39042e2f1456b90cd8e2a25bc9bd4cb9866632e482fc3af0b8a130265ccad3088e2a648ce91a1091229fc2238ab107262b7438f89cb1496283c4058cb9134e1024205894f119a1a0c33f8341019241ac82f8d2489130ccc3ee8fe515920ccc8728a990b92111c5588c5715b20bdc82b8add10522f5c8ce938712521db456b83eb0911111e199844721ca0422223c5fb06660a6c56c90cd074a0ea41bb8add088e1b1c33293872046476439e91aaa3b343341bb83a9074a0ccc14d8add088e199436391d10d2a132c8e9c5fd00d9474610591dca04717f46c14e1d808619943ee8d6b042e2f446f4444795322b2456c82f714fe272c5258a0f15a6466ca6c89a7135226b44a78cbb1bbe215ca748dbb2046154c2239387225e474470e8b7b00862d7c10e8d6aa3a315d45654447888e06a423750cd86662b2c14d8ad914fe1f744e58a4b141e171483890c522d6200c9c38ac9130e2a6441482f700862b748cd881f219a1d9c3b489a7135226b465d8ddf10ae496c6dd846f210a15d492951c99a16020a8d5c92915ad45a62e589149e572e1c3e78d80992f134c354433386662b324a3c6d1178d0cce7958ad90666325c56a91ab15323cac56c822122d22b2c83985e7159e1d8c568848509ba18344a34c9795aa46ac54c8f2b15b22ac40068ac922d229fc3b1837b2342088464b89cb1496283c2e288371596515c0218acf016e3bd42f384c91ff2040c56880eb0146457c61c88d711b607941098c591722210440f82450d524e74632900aa2d346ac2e4804b06a63f92795d169156220cc64b86d115aa46ac54c82211daa2b3c565810909ba29fc9a28387008618dc8fb8ac9115624345e782430a021f54795516980162b7464b86d115aa46ac54c8221239220d476a8acf22d229fca2b8acaa2d317248b451c995924e1c75051aba3a22b3c8e491ab15b147268e483af06670ccc56a51d1a3920ea455883b3075e2b549f78a7f1592002c9048adca393472441991c915aa2b6441b8332a393325c36a91c78b8a201a8dbc669010546ce91684888be3171485b85f11d0d325e64b8acf2352002c56e8acd0b8a20cc8d986d7216e055c4038ac914fe0ea49048ab0a3672a6456a8ad3159a325c5678651159613746a0895d113642ac2f38ad0992f46a48d58c97153146ae3ef86d7181d325e56685bb0fbe46a456a8ad30442325c304923318fe134c0758833195a200c4ab895f06ee3b3c46f8ab106e641c49c34c9795aa088456685bb0fbe46a45698c9701d616cc2698cad12ae3b3c5588c9f1be5325e8d48ad5159a088456582370b761f7c6f988351ce2325c4018a7f234246741bb8043187146a656a93f5232b2b742fd8acca3271724402469f8f9e1a7c1b851918aba0b1c5e1517d9766109c7fd4b7da7b2406c5be4e15889a385289ac76921ab112c40f50cda336202a82fc4bf1595411e4548226a08b3cb433f867d03d212f2259c6ad096540868248d82a02745dc530ca6126a13e2e02090289ea3068492c4f3d8142158431085ac9e7717e48ee862f0c624d8a761c651013539661c094ac9c170e649714c9b86fe404a087c387021d2d4e3e79046904f165c5a9476d86f2326a1a6c01b06990f7e00d882683c319643b64155865a078206cc33107bd020e06c80828297052c041415182a2020a06ac0d50105034e069808281cf055404140bb8176020a05fc0bf010502e605c80828147028c04140198032039a0acc01902b1005e00b81588207005c0814dd7955e491c5814da796922abc5788c331605346654a8aaf19062c0a66ad0490bfa1ce45894021a68e1cc4502802103a92d563b1898193a62d5457241d59616075458244cd851e241a010c1770daa16fc50287390e623114ac687df0e9e1cec3868667099a1a540f18b132afa241c18d8da7004113362df87df099a006425587bb130216ca63bcabb03be2b423fec0dd152105de0bb90490e6217f458585fd1ea2) (ReplayFast.packedGroup 6 0x2ff425c867b2402463487a8595119e41840628c59178213e47ec4bfd80ee502c20180751f6222248f58d71147a2ffc0f78e0d20c1222640488892b9e24f603a88a58bce0532444c077281a319a2abc7df0b76327a03bd201101228f42ab920b106a119442d80751ae21e4c8b685c50e2a1cac2f890b7145e476c83091df044201dc373c31d03de3b3c8b945578dce155c8ff47b18e3a370c7ee901917f5155e03a880923be1fa44cb885b18b241842ab91db0fca010c36e87b105d651723d8c7e9132e2e4403a8d7110b628f441c870d0f861d746c046e78dce06dc0de87b1087e28f4189855710b61c3402487e7103e3f743ae92d30afe15f403680111946116466d8fe88f6328f418988390f620ddc24783eb188d1ec637381bd036e28f442d80751ae22ff492687b10afe15f4036949f00220a4c8f287ef057e26444cb898f18922e445b793d3139222245988e790816455c90a48898e2a370c7ee8bfb14c638f480c485b80ea48a23d8ca3d0626202441c87e500ea493438692d30f961fa43ae802b13222074ae78c490c22184c40f880f07d6123c1d091e508aa102c91146e7947a0c4c41c86e7092612541f583771a3d1b9e37387eb087e28f4404855723b620e43f280751ae22ff4386898f103e31cc3ae92b5220e1c540158a6b1672573c73c8c9b07d6014c8f246e78aae0e2c8ed4557947a20e40df920123ba01ac18886e720f20fac91c85571a3d1b9e03a87e5147a1c3440491df0dba347c3e1879107d60b9c249455786fe4792295cc6311b501de91691e480eb202403a920b147a111c900407580ee502c03a93fb00ee2d3ca05407580ee50349268c7300ea01bc038922280eb01dca06940b070a2d3c03a899b10ae449a11dc7e1197901d69268a3d0f2601dca058bfd16f6248c42d88951a4a24f44448ccd281a31cc40f8385169e26444cb898f133624d46638b6f10ae08ec03c807520a60b4416387d1064a0ca4193843108de20f40a181ad022203cc30c85db23fe1274282423b80ee502c5a7899b10ae263c5b78997198e3334a068c73070a1a6c5fe924d147a1e4c9118187031e4234237843106520c9c8ff80371a4a2dec452883d1246089c42d823b0a06126c282407780ee14ac2ab8a3d10721d743868b6924aa197c3e5831123ba480232fc1b710721ec42bf8c688aaf01dc51e870d107242843e0452b80ee28f438689e080ef01dc253c5e7240101de32f924f0a5600440bf88092b9e28f4366906123be47fc3f6898f132e331c4c8893519221a6c9268793133e20746e09255094e488c03980771eae1dc48ed89eb16621cac4309201257a479418e80e31dc2468a253c04d1a3e05842ec85d7094e155c3738513145e3cba32fd24f0a5600440bf88092b9e197c51e86cd20c2477c8ff87ed133232044c78b6f132e31649268611107206dc87492231c7e479468f83eb02ca059c24883a3249543a68298455064a207c92b92548a5728f42a688092b9e1b348ef87ed132224d4926852b133e208422b92231a3e05842ec85d70a0e160c87491ea8a5728f404588092b9e1824306852b23d5197e51e924f087e197c22d801110421824929871523da3424295c7f521d214f429551ed947a493c32f845b00221e0438691eca4a728f436690611012477c92787ed131e197c22d8781002210fc4109261103e2dbc4cb8c590d361e4c535925724a549864048a3d0e1a184c8f695cea4af47fc829821d058e0c7412291e50086476c95e92008cbf10fc51e86cd20c220248ef924f0fda263c5b7869b0f26495432f8a2f14d6495c73d821d1231495e0bf84628cbf49549268325087e1fa4231898f18f605fc5b7865f18e6414c1fe9216a49f202451e86cd23be1a6c9268793057e493c21f84590fd2263c63d8b6f18e64954192908d244601341fe865f24a5493e51e830b10121b348ef870d0fd2263c5b7924f22ae479441c93810afe48e4180525595ae1c545695253945e2462927ca3d06160afc926870d10724e042bf924f2446057471f806d23ca1094180524f947a1c349c0857f1072202436691df061647fc8308c73249e113c40d92530c8a5272929d453273d493e51e88390fd2265c663830b1b8220747ab877123b62b5c0df949ca49b1ca438d8b30a49733cc8ed4b9f8c422e7a924c1b5026548f63c08ca30d793d7e0678f5e8f231f0c5db8790a4532cbc38a8b38a2db28f48b686cb245145b69008fb123b62cbc6b88a3d0b8a42dc830822122da48b683991eb01e647fc19d84dd0fa241028b6c8091f6228f42e290b720c2477c8ed8b2f166247947bd916d23d6515c8ff516d8442171405b8ff914ea03ac8b64fb18fca28f40ab90611012482c5978fb104420ec41d591e515ce50347504fb19012482c9008a3d1f6220cc2f892b6a4570c448ee50a18e1a28f42bf88390f860c4403685fd2401335e1d1923901b6335c24849e190721e0485089e0a4531f74621920093c31e04008830b0f851986193866081fb1f8480a85ad01fe03f44f0403d89d613b43f0803ca447485c598872b2b39485e38e87152b3547b641c857d0b6a43b28efd1ed20c2477c1c4920aa42b1c543958a6b16fa2ce284bc617212d47ae58d8715162d477e90a91eb23be4b7441a804b0b960d4c8b45215a3da41841bd91e4a4032c3438a8b08a3ff2bf438a8af8a3db)) (q (ReplayFast.packedGroup 6 0x16fc3ef87bb0b66188c8f094fd0949023e047862f0f75023e41485bf0fbe41c408f808f100a30041bb81250bf208141318319a1f200c2131c5bf10521f7c83892b7095e149a102c7df06664e1c9f083251db204d68a48f22824b023c2df8de11e8a17e42678595255e020a047c5bf023e3eec31785950bce17e48e785bf23ba1fec3ef90710092478c04580890966049436d84f10ebe081400d823504c64f343c78319011e1c1a092c4eb1e8a4bba08fc5bf0fbe047c48a83ab024a49cc06f86470c5e17e49488ef92465049608f8e430b7e1f7c48a8829075640fc06e81350cee5694777950b009612dc19993e1068e008409284390406082ca5c806d0a324f2c3ae87631e2e1c1c55383f304de4eda21cd03f023e16fc3ef8915105204d4777950b096e4e1c1a3802108720eac33383550d2e3d1429d8b5709564e843dd86210f1d10e621c820b1e0a0ab429d948e896f3bbc1a3832b0fbe241a1a3d36724c504d61a3811f026a40fc570844913260fc63369050826b04d41a3c5bf0fbe047c48a8829271504d608f8e430b7e1f7c48a83ab207e2b84367804b026a0e0454f41358d9e0ccc41480dd0b7e1f7c09a92e1166e398c1a388f8826b04d417b8aaf1c1a269c1a3cd7f068d04d69c3810b0b2e04d41f983f1147629dc1a38d7f11f211bc6398c53030e3dc21a3ca6901d6049209ac46b11f223dc6bf8c4911c6383451d8a77064a29a470d908d068e2da208fd03f01ba042c2df87df0b2e041c08f81351052200c82a906506ee42ec2fd84b7066646849c384f515662a5c5058a4705ee3c8c49488e3278611741f589f9078e23e46bf958f211a35641a3cc73068d13d64ce8332896f20a42df95ab013e56042cf936b09d64ddc74184b70c4214a209ac107023e40fc09a86cf235e0c742df87df1db20de42248f23207e041c08f81350d9e3b6427a8449235e03742df87df18924cac3dd85b109a6445c07580ff1a62236c6bf8b91125226147ba94b90ce6139c008828927421c2c386875d16ca32ba27ac11f207e04d436793e1020e047c81f81350d9e46bc2df80dd0fbe4e1c76c8379172e1c7c5979513103d04d6083813506664c3c0ef8a24826b047c08386db0b7e42ec02580dd0fbe13d43078803024a03fc3438ae715be2a6c559871f03de0dec3cd8cfd26d649641f58f7509d61fd40148f370c3618ec69a9299026a0f940b681988d0f16fc9b58ccf0fe9183e1bb85bf020e047c36d90bb09ea03743ef868725ba3184307879b08922e5c798479b949e273c5098a9b15663c4c57581ef063a2d6c6e8879b19f91a1e2df87df26d63dd42759377202a18243118cdd023a496469a90b30d0e2744a1e44f595e24dac2758ccf26ed047e08385bf0fbe311436088052b1a047c47e8dcb27ee08b427a48fd8b7e041c62287df0d82201406e958d023e23f4630837711fa29e43078c8f157e513c1168f30991f23f418e8b971db2293c4e78a13153608b40f78dfb15d633f48918b5b0f37102c64589751e46510c3cd871308aa46025cbc31d172d31861bb87df157a2b9c59b8f7b172f11247c28b6491fb4b7411693f70e3e2b9c0068b2e845b37840bdc66d26d5047e1bb80dd0fbe0ccc8d09387261e3e1499c871f27e5041e06e85bf0fbe569408f87ff02f619946e78de109da041c31791dd0b6203fca5c8011040208b496f8de91aee0cca083c11f0fbe16fc06e95a502f619946f090bd020d20560eb87da82f71f7c3608c451d362294abf93f71ce605ec40a941328561124aa981ffa236255a08fc7df0b7e5694025811f105220dc3fd812501d607fa2b0c2af07c907fe363957d0cee158478c8ee9153608841bd831d03fd15866aa93f683ff0dc498388db0c122e4464b87ba82f723f43888b39001a2baa092cc610b61047e36387df0b7e569402588031ce2047c64785b12b8e16cc94486090c42445c5bc84f1002205ec09289d12afd05ee363812d02f6056400c85fb23ba3a6c13e85610e1a2e5c0ff8815087e0f922b0c6c726e23e1a08fc7df0b7e200c08f8ead0c1247c432685610f753ab673886c7260d3a6e19981df2af90b0658d8b1915421964160871125164bca73cc637151d39061f583f907c20cca631c2e726c1233e1f984410ca21a6c192822121a6318c46b88db090a322c4718c59162a2bd452d8a1f150e35241e385890b16010c09e88ce9c1b1c7c8994db3956a29f479c8a96997b06dc0084c5198a22c3264fc37b070e29f264dcead1cc9318e1108e4097ff0fac2304a2595862ffc5124c478b722ada5ffc9a718f62ffc3f385bf15892ffe4d38c7b17fe3a6c5624bff935a215c62483bd235e1f845618a97234245fc2278ab3106e200c1bb8f2297fb077c5594a6194c236ca5b9c84f12ae43ca42dc833238d183e57c8a9d15be458c55a44f99ede1652078c5830c1e03c42d044a7a3fe01d640484f9241601dca0587e700ea11344108613094e573a03ac85b00ee502c89b80751ae2265c5c88beb1322312492693e3244528f62a3911891131134ad144f989f201dca0591db0706222420381ab281a24f688e880e919f2dcc12148899012216c03b940b127a573c926888916621cac4e987770eea27a4ace488980ea01dc38a92b689f322248f587df147a170c27c91e51066245227cc85b00ea3ec444491eb0b8601dca058d71147a) (ReplayFast.packedGroup 6 0x334e53c8b2c99873424694860d2b4e2cb264bca9115da351458e48cb91962c12647c6671e521ce44e286911cea1c221a7c28f0fb500c61a7803098df037c25b45578b7634542ab80b698c33b3c4ab4c5da7ae4772623c7d1067530ce0db9464983f06dc6344c038e0a1c242b3852497a7077c1994b97906e30aa5c2c3a912992d6e3329028947b020c1ab4a258762464a088c5bb147a1652063c0c726ce1f7408889ab169256c471b49ab9c6e4d9c3ee80c71356310c78949ab82224d9c3ee80c70eba26ac7998a25163a10cc7a2818501752896088846523f2179c633891e9357171408887fd071e100c2328b410ee629bc4f793670fba1a6c4d5823723f248244a892351d422c7406688cd1bfa089c5cb8be129ed26ae2328111018e4d9c3ee8805066e03741da4111a6ce1f74063876113562d140888e37232643942e483b115522d6c789904f144a3c525add3670fba031c7698f32944b04440638ea31e261d844d58b4526ce1f743ae86651dde37a4799821728563a82088ce370ec233b44d58b4526ce1f740638c430b8a3c4c402837702223ccc9b689ad10ae11244a88b85142b04349324111a6ce1d842e289ab168a044432786650cde19c478a80831b1e3442088c0c726ce1f743b08c431e26171440283a915520bdca15837719da26ac5a2875d0d76085c50a92dd1016269c4d68cbb1afe215c6b58373022211ba50ac761018e4d9c3ee85c5100a0ea45548c4328560ddc7898ced13562d148118a150e1a3874669880a944319bc338808293f311340d49264935738dc0638c0326cd264e3068d32930b3fd484f40c79c6e17ec063491f96521d8459348fd876231ba27bc0d5025905a66b98b8881372bfc59d8b2901362c72063c0c70bce38da063d3670d8e4b7436780c702d22d1427b8a8f1f1e38da27bcb271016269c5868c23017613d458d4169a82e031c9b386c70d9e1f7478a87610ffa2aac594816912962dbc64c8b0f017613dc58e881b1b6d13de3fe85c5017641c458e8973158505a69bd8ac31fbe41c209dc5c520e1031e9b386c70d9e13dca0b8f1326ce1b1c78a86cf09ee194c96e88fd146627bc53787fd15fe2aac59487730ee2202c4d389ab129e448c6d78d4913d214a40f381ed097637246928845080e06ac09d80c702d123f69b386c70d9e1d8427bcf1525ba2d045a28aa9164e2bac3b3876910162d0457e89a7135226844a78c231bbe23fc6dd857509ee19f434181ed0caa1f3453589eb145e27a4ace884d16be247c79685130276176a27bcafd09ee2c3473f80bb1635026e2c1809a905b1a142ca47f58c0a2ba22cfc8290b3d1e6e2df87df0f7616cc31194fc8ebf1b1c74c46878ef61c12307c761220912a62048fa9095114a64f48bc300ca3ee2284c5bb0d8e02da25bc445041631742ca835709923d12222c35906ba1f648368f4484ab19ac8db40f1952e095456284b3157e03c4563944f095e3cd4343935681e32a5c12a8ac509662afc1108a7d1566562452389c714164b6c4c88997131e266c5c88b6f10ae381c55880f11576513c257957d0ab244dc8d393fb225e0dcc3ae80ef17a637ac55e40f1931e32645b78ab3158a088452389c7096e2ae407985831ace03c422244b79566333c4cb8b91131e2dbc25b80eb0442513c1b687cf0d4e134c62385ae896f0884a278372896709545628a7d1566562454b8a47138e282c25b85290c1e2b1c25989911336312449a88570ebe2ae4a27921118b633344f48c7327f644bc304879b01d60dbc1b987d1065208744318b5f111e2dec42081430a12176a3cdc7e1183e2ada3c7c2170ad11d7e4c786ad993213d2307c4b70c1e393a31dd44f18cd183e5598255158a183c5618a970fc214a425b8a7d2b12291c505944f095e48443ae8f330ed21d9c33687ed132e266c62c885713d201ec4518ab5008630cc92d8d6b03ee085c33b8a208c1f14a425b8255158a2accac48a97095e1f843ae860f157a2acc908944f0f261a6c52389c7141631cc4f4863b05a2372448c8ee116b21a1e87391a08c773abc661460f905a47144a482171d5e2ac2294c255158a237c4cd84b289eb18346db44b784aa2b145599589152e12dc5f18a7d01e62b142578ab3289e291c4e38a0b1c0248441b987d106520b44259898f19322f7c70b8b5f1082135455a44b795721f8412a8ac5152e2accac484af289e29f425b866d0fb62ad418d875d148e271c50580430fde265c4c7899b18b2331c5b788571a9e122c7e4925b042e42fc26984eb0a06140414785530a662ac45af89f11c1512de5629589152e291c5058ac10ee61dc455a80430fde26646408821250e21ca12ac3b5096e13d455c852904aa2b0a294cab90f262adc2dd916b017513d655b944f18ce179c55d44b7956a12dc55f8a7d15662a5c31b8ab90fbe16fc4a3957c896f2a5c55f83b514fa2acc55a863715721f7c2df8805223e200a259cb4f156512bea27881e894b080433580490206022c5bc86c722d61a4c1da82b5247e08a40fc4439840e099a05dc11f0b7e023c05d862f0bf217f463f92331af23be42ca40bb823e02ec1a3c5f90249098e8ad9185270902ee05d85bf1fc102ee08f91010fbe16fc76a808f023e02dc51a86ad09d6461405d87da811f047c2df87df011e3b5440183a90bf21b6c09286ad09d608167a287da824b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293c41dcc4314ad1a3e04b8093072a20ea343c1d3069219b434993470b1e1c2a2eec3490cda1a1c2ee86ba8d0f074c1a4866d12a917763368349079a08dc0ed446983a611a477f8a6288d311a452382370cee17743ee8a73072a3a4c5f292f08bbb0d243368237178a0f340ed44698ef6291c18a8a77069219b4039807100de0144026804f0ebe566c0f786870bba0fac234868f042e2f143ee8dd314e511a61f58097012a22b462c8fe711f6292c7118b7f087e105c527838d08d11a1e027805100de01c4039804d06921d7cacd831514ee1f5c7768bc5175612c410b828f0d1e292c7f388ac8bbb013c028806f00e201cc02683490ebe566c3bd8a47062a29dc3368687042e1a3c45689351fce292c1f38bab026e141c382824f1706053c3f08a5f14b6160c30685dc9707093c0a7858e8d1f07bc04b809304811a1e1a4877b062a29dc3368237178a1f743828a731cfa08563868d9e83a7291c336823700e601c40378051009a013c0f189c50d1e566c10882152b0a075c0e982b917061a1c5374b83862a29dc1a4866d012e026438f8b8314e61f7435d8cc10eba1e1c3cf824d12ee25d48138fe7149e0924525468f83c60c5453b8a47012e02543478a4f08060e3423888f9119a46323afc7311ce91a3e11b89c5148e0d24347875f1efe29ba3afca47046e271434781e3062a29dc1a4866d012e02645c18a730fba3b043af8ebf03ae1c3435d8cc10eba1e1c12687a112ea31247f3880d14960fac124468f83c61a3c73a8b8314e61f7433682371c622dd41a78c8e9c6319b438287090f0a432a647c1df14952e0e1ca878d8fd22f9478f4315862a298c33683490f1a3bcc707478d846e0d2418a8a630bd6323a18acf91149e0e043c68a730fba3e44527831514de025c04a8b83003a292c710844308dd38861a4866d012e024c47c88fb1976377c1228c211fa52e0e1a4878d14e61f747c88a4f062a29bc33b866d046e025c04c8a4725e222b465d8c9112ee27fc3d28fd314961c343ae8d970d721c0c5c18e208f1b0c545378677046e025c04c8e3107121fa44cb899b1bbe316442b87a51fa64bc4386878d103138c67188831149d38c63f2831514de19dc1a4866d046e025c049809908ca0e6c3f49061132e0fac6ef8c590f4a3f4c9788f1f048a1c343ae81e3042e1c0c35d86bd0a7a1f5c40984b1239e0d6c1dd8f0f01a50c561a48237001629cc18a882f1167293c357c39b0a73025c04a87e91336215c224846e862b19b43bd87330e0a1c0c3e187c1145a0b5429c8315181221ba1a4c3491fea0d241bb86af1aee200c4598837148e0e345274d778b8a295a459d0710702293a1a4cf6314e61b2c537804f00a201bc0388073009a4064acd82370692291c97888ad197632444bb8a571aee29dc9138a4f13fe167c52543499ec629cc3658a6f009e0144037807100e6013480c959b012e024c04c8349042e091465d897714ae22cc5f6cfed14ed22ce41491b286933d8c5398a530d9629bc336809301320d244598cbb17aa25dc28184d31e6e243e3ae8fd286933d8c53986cb14de013c028806f00e201cc02690192b3608dc04b8093048a3c7c1a4890f03c62fb41ad490f8d9629bc487891112ee35dc53b8e2f905211726bbc09701323fb2487c32b1496294c33680930132140c2698d771e6d0d263658a6f07d638bc19583491496243c7de84b9005e295a487c3eb121e245c624885720ca293c2148e3114ed419604b8095088211a2717c1e30d9629bc04b8093012a2fb41ac83a507561fec5278a3f1c5e245c443885702320dac2344e2f94a619b404b80930132140c2698a571e6e46cc3ae8e2f14ed2fb6529866d012e024c04a8099018a41947de85030cf6134c52b8f3702121d7451f879f17da046a832c0c50126025448b8887023640fc51f4f638d5e406411b809701261f943f4899718b2331c12282170dc219b404980990ef61b0c7b18a52a0c31fa463c94789ea319b427586c30b5a3d442d9503f81be295a357d0190cda1f5c3ee86af0fc229cc81f8a5a8f1b02541f584290f1a293a81fc389046e1fb44cb899918b232049788f1f03c6295c81f835b00ba4d2438187050a7a0ab4036503f812a031406f90b9147d40663638a530d8a40645378a730cda025c04980990fda265c6ef8c59198e3c7c28281e30972387c34b50198d8e3fd61c48a729fd3207c40e81911fc23fa45af8a5f2192296a7f4ca232192287a7f0c6150c222c527efcc6505f13eee97d8cae9e1f3c3c8764fb18cce54127d4cf45010d3e3e0db86450efe4b4a7c3c3a320e93dc6339852326e243b242ac3a110a93d5e407880b080e1ca44324f3990522002798c6910d26132c10391d2999319646644f2f8e8e4772794d07500ba2eda78bcb0f0e3e2c225b1ca3713e62d8a78ac6d3220d3c4e1d7894c9dd3078c769c5c50da2251c3ea8ead8bfa2eca74cc337193e0df453d4e83818e2da273ac66d0d0d398e6248d12879322ec1e44e438e3e359a70ec6cd220d332626e876b1991383625c87e9132e331c7de41c98cf20722250c49f0941381e4188d029bfb0c2c41c81bf20ea125402e925c9bf701ac03386069bd733fc0414daf8b26163425b4d8f87ee0f226b3c7e717df2fbc3d24d3582ca059c08d4d1581aa1652676c01b0cea300a3d8c71b0f61337615b817900d9) (q (ReplayFast.packedGroup 6 0xd243a18a771fd61e3452581e3051e0d3467b434983ce29bc0e28a730bba1aba0f3c0d1148e071453985dd04ae1f64027807300a201c4026806f03a6567404b809908d21fa43c6899703c6377c66387a51e363ef20e2c0d1148e177412b87d9009e01cc0288071009a01bc0e9959d012e02646258a6f018e11a436383591e3e078c67b869309721c347de897d0f3d03462ee82570fae074c1958a4b01a20714539829b14de031c0f393e7149d079e04b809508823f4c1e1846e838b095c1958a4b0bba025c04a81c503ce293a0e2c0d10746095c1958a4b009e01cc0288071009a01bc0e9959d046e0d2453b844f03890d2606881d30bba013c039805100e20134037959d11f61e343f48a6f03c62644624862b1e02566c1a48d3c8c571fa44c88c490e1a20341a4c3eb207e0d720e2c32b149610a40e2881920d218aa0e2c82f125229ba068c2570656292c027807300a201c4026806f03a656740e280d114ee0d24527882f0c573b2c537434984ae0cac52581c501a229dc4148a730bba025c04a81e78882214423740d184ae0cac52581d301a20a6c74140d1947e1774027807300a201c4026806f03a6567453980d111f629ba0e2c1e714e628fc12b8f450bba1f5c6498c810126025408c80eb01e6296c27585b30c5616da068ca7304ae3d1424c81d3066e177418d804f00e60144038804d00de567411b89fb012e024c4db878d0fd2265c4cc8c59190209140e2883b0d8a566c3299093069202ac74880d090771f5c3ec8093012a0acc4028a5a83cf2fbc51f82570fb2013c039805100e2013403781d32b3a025c04c8793018e079c527883b0f3e095c1958a4b147e3d144bb8d7f1a8a296c441c4eb0f3520ee386870f0e22298c53b86c711e5079e0e98793018e095c7a28499066e1774027807300a201c4026806f2b3a27ec04b8093012a26dc04c83a5227e566c3878c8f0f3e079c4bb88830236046473380a51d2117764bf825706f6291c1c08a4f071229cc3eb93e684af095c41d8a7284af074c027805100de01c4039804d1222566c12b81e30bba323e027807300a201c4026806f2b3a025c04c8f1f115a32ec6458977224629dc0058a6f018e1c3c3cf45dd809e01cc0288071009a01bc0e9959d1222566c329825703c6025c04c85dd0d9629bc063870f1f961e7a2eec3770fba1774400497f870e28fa488c25703c6074c04b809301321994529883b14e61f74363891114de031c1ac8241042e1afc26995171fa517762ee8837149d244641d8c4b14e520ee12b81e307121e321acc97f1fa5095e027807300a201c4026806f03a6567412b8a4706b229cc41d8a7717ca24445314c85812602642814be5872a07bc9bd8ca91e3d2446027807300a201c4026806f03a656741ac8a7304ae291c1ca883b14ee23ec53786c519ee0d645398257148e0e5470648fb812e026438886869077095c523835914e60e54027807300a201c4026806f03a6567404b80990f4229bc23486650fd2265c6ef8cc71f7a12e434b870d0ec21e7a3d0c395009e01cc0288071009a01bc7bc959b03de1e32234c07300e201bc028804d009e566c7e78ca91ba10d661ac8a77001629bc0e98257148e013c039805100e20134037959d17ca25dc4a789111ba2298c363846919ed0d6612b8a47009e01cc0288071009a01bc0e9959d06b223ec52787dd012e02646258a6f018e1e844bb894f1ba2298c363883a9897111c52b48fb88060e34347cf9928f10d66039807100de0144026870d242e19947d3425783a6095c539868f06b20d6c1bb83a507d6293ca3c88fb1bbe312a347c25714e6074c3478c4b97ca2fbe14d8a6e97cb1e4c0638fd28d1f40fc51f80c5012602544bb8883070e046a1a4c39f192a024c04a839f0235095e027805100de01c4039804d0d1e566c0e98be514ee095cace87e70692266c1f5885706aa03141bb8bef18951a3e5f28a7704ae0314027807300a201c4026806f03a6567404980950cca32146fc83770fd61a3c4cc8a6f19022ecc08d80db147d321604b80990d8a29bc3888d6697df024c04a837707461fac6428a3e97cb2f9412b80c5012602543f389991336320442b811b147e2fbc1aa83a318970c545274bef87d610a4a3c8a4e97cb0ddc1cd83550852293a459c69708d312e47de425788d228fc1cf825714ee423c1ad8a4f07d6418212bc469147e0e7c0e987eb13223124027807300a201c4026806f2b3a0d6c1f5864b1c761c3412b84a688d322cc1d183588693312c3f342579e0229ba0e9c09701260d240e9846904ae29cc1c487e9132e377c62c8cc71706091410b86bd09a6024c04c850314a52e0e04b80990eba1dec3d18a6e921f025c04c8e42900b03cc08c46af9e02078c3c6468f812e02643c687e903c6265c3498ddf1c3d11a652784690d5e29ca234c7dd149e0d2423485dd86ee0e6440285cb147d11a60e9829b14de1f745278e21062b1124a3541d3862a29dc04b807300e201bc028804d0132013c2348a6f03a6566c38f87a5148e074c4bb8cbb06f63f3a0e9c5dd08d229bc0e98a47069219b404b80990fba1a4c539870d072a1a1e5f787e88bbb11a45378a47069219b42ee868714e60e543f4868f132e085c6ef890f0d751a1e2348a6f03a60c5453b8a47069219b404b80990d0e1a4c3ae870d0f4225d46248b6512ab) (ReplayFast.packedGroup 6 0x9060688a430d9a0c4c69f877b0cda01d411581b100da20e40de87c918d20d3204cc1d7009e0144037807100e60134049959b0fd2266c42b89971bbe025c04c87a50e1e1c7c5358a7702363e445274093812629bc0378071009e01cc026805104820d24768424183ae0344521866504821fa44cb8cc70d9244447de42418e1a024c53781d7012e0264343409383ae0344521809714ae090452780930e1a1d0c3a2875314ee1a3c7ae84031496291c10480e12641024e1208a4f01a2290c369807300e201bc028804d009e024c523902916b6199c7688d2f2b39090652b80d114861b4c41c83130bf629dc03a821703ae09043868753037a1fac325898f07d62dbc6b78493148e10fc952424190720344521831300ea441c5db87cb0eba3c2c32f8b691495024e03a8217023611247cd88f880eb075c0688a43012e01cc038806f00a2013404c804f04ae0d6452b80750d9a1b24537959b065e1fa43b0899714d6377c7038bec80eb0ba452b8a5b08d228fc2e0835904ae03445218de10482264403a8a630cca17ec7c58a77148e3f9c9b58a4a80eb09044cb8cc704ae0ba452d8469147e170407e84d31bc2295c52980750126026427f84b90ade1aec29c85fb14ed15be3388d148a73265c6ef899119160344521835908d228fc1d6825700e601c40378051009a013c3ae8b83065e5674537912303c60212282d38d23b911a652b835904ae0ba452d807503ae024c04a85b904822664640811901d616cc61485b109da188c22780111e76292a1acc1d70a72293a1a6c57d00210c567f38f2284af01bc038804f00e601340288ed1069229bc52980990126075c3f78997198e140c269899919020ba452d807501a2290c04a825714ae18242dc85b301d633344108119149e10fc4c48a3e85d3294c2cb807503ae03445218097012601cc038806f00a2013404c804f05d2566c52b87eb132e26646638c811f7a530c28183590972134c51f85c7062a1b34537832f1ace1d7438786c30cda29aa18ace8b0d7e19bc68a42e994a601d40eb809301321fac4cb8cc70a06034452184d309ba16a4533425794b6294c03a81d70126025404c850314ae134c2d685bd04ae16da08dc1d70629041612a869480eb01d4525810514a601bc038804f00e601340288ed1089e075c3f48997131e331c5b78b691cf61a84642410580ea292c5298105131e0902082c7e114b6113c0eb8821012602645b78a690b3a09044cb8cc70a0501d603a8a53087e1774527845908b600443f280d11486041452d87e3023625dc6338a5f069a0ba4537434d812e02643d289290e1a268c53542e98d9a1e0441c82e8820b177452787d703ae0344521809300e601c40378051009a026402787e11da20d243f78a6f132e0c4c66385031fba134c535877f0c4215f4969856f069a093c37d921b206501d603a81048693075c04b809908d1046e63d8240820b294c3ea81d701a2290c04b809300e601c40378051009a026402785dd149e0d2453b87eb132e263c4cc8ddf198e2dbc640811b147e26245378105121e1e947e98a4714c61414281870d063a12e4348836d0d921a84768411b8fae075c0688a43012601cc038806f00a202540268099009e046c1ac80c514b61f84768881f0a061a841b6831d148e104ca6945dd83ae2d3c63c946a88d31d8c5f887e880eb01d44cc82408787052c036435983ae024c04a8804869b01a4039807100de0144026804f20921cfc39a959b14ee243c53740758892293c5ea81d700e601c40378051009a013c1a48a770fd626446248c9100ea0fac209880d148e1c3418e833d03c60d34acd867b1f790d363ea88b280eb1124527834914ee1f5c1f0807510720d3453740758fae0f840eb8449149e0d2453b87eb132231240688a431c26202c1a68a6f0626124c5298f8f0c8a01d436987ca869b075c3f58991189236fc535828523ba295a1a4c7d71062384cad5425781d64ffa120c7eb03af0344521837f07160e145238a3f149e0414189883913123e1c0e9c43f247215fc2a58dc5103d04160688a4314de01cc038806f00a20134027832f0ec21d8c5358a671f2204143368a77288a243cacd405590720c4c4c88c49103e10fc02a91d9091e06dc1f5877f101a01dc0e2c6d3196903460688a73071203445398bcb038903460eb8a5b03a629bc06881e780de01c40278073009a014476887632192229452f41d783ae291c0e98a6f00de01c40278073009a01440688ed120e6003452741d783a629bc0378071009e01cc026805101a23b4404b809903ae32ec0f34211880651e20ebc9772151074e0e98a4f106a03440eb8fbd298612e4738855714ad075e0eb8a47122e22d40f3c06f00e2013c039804d00a20344768809701260deca2e41d780de01c40278073009a01440688ed103a6293c529822103ae01bc038804f00e6013402880d11da2025c049809923061f7c52d94891992245c53588b51d52078c12041d780de01c40278073009a01440688ed12b36194411081d3149e294c8398a5b29121374457890c83a70e0418a88f9197607160378071009e01cc026805101a23b4404b809328b903460688a4704ae013c039805100e2013403781d32b3a08dc0e28a7303ce29bc1a4959b17ca29dc3d081d704210d260f38a6f0d8a034452381c514e6177412b87d7046e))) (q (q (ReplayFast.packedGroup 6 0x3f9450990e5140e034451341e78bf6286a068d04f0212282a047ca1b011e287c0f3860d01a1079e0478a1f006a00e42d2892f18b2079c5058091143600ac51587dd006e00cc09d85c51426431450383991ad5079e01c808f143e00dc73b4091943600ac51584471465023e50d802b1456023c0f385bb012202ea120cb6f1379023e0f38a27106620a441b85bf146628ec509871f0482281c8278a0b011e286a120c02b145600d48628a711415079e0158a2b0d8e079c4c68a3a83cf079c1bb802b14561b1c3ee8241141626f446b8c490b7e1ffc6898837142509060f383a9140e00ac51587a914660e945098377006e00cc01a844906e6236c62c8d6a83cf00ac51585bf22d500ae0158a1f05d21f7c01b803903ce1944513834d0d521d8c12041e786b24f4c4af88df065e00ac50f82e903ce11a21acc02b143e0ba40f38a0b06b20ea4234cc3f14350d6650593d312be281c0f3802b143e0ba46c58a0311be22d401b8033006a0e1c234434d92be237c45a802b143e0ba43ef81e7006e00cc01a834d14161edc503835908d3090c0f1837106e60c9419988d50892284a1acc1e70056287c1748d8b14061f7c3db8387140d0d364af88df0056287c17487df03ce26f41bb837b1c66281a197c37713790ba651b82e9069a28ca174c69b006e00e4174837f070a0e245058a13140e048c513885919590ba619782e9140d0cbe01c8037197e289c34d803517c60dcc8af8449065e282a174c1e7006e00cc01c87ed132e31646638b91048a0ba46278cad0d520bac5198a2f144e1d7439887c7142e15c4281432f8246284a0f3c1e7146e0cbc1a6c85905d10cbe19788391465048e10483a106261b4c6d6826d04ca0d2494695150092048c66c434987421b4c104831304da36b42138bb30cd249f40698048865f284c0f38a37070a079c51b8037006a1fa44cb898f17222dbc8fa93d285d300dc01c8e6a83cf079c51382e9146629e44148a3a85d30ba40f38a27106a284c01b8039195a257c46f917085d3282c174883314650ba60f38a2714f21d8c51d882b003a284c6ac8a0e848328cc108c6d1181d079e0f38a07006e00cc01c8833106e28cc50987630d52257c45a83811ad5079e0158a1f0d36079c2ef8a0a83cf00ac50f8a1b0ab628ec3ef80350b763c4c6aa8a1283af26f4505416d9066199c010956d0f8215f48658702805705b4511858300561a6c01b8033006a00e40eb8a370c1a169c4978cc7172232b435386a9144e193c32c875d145e008434884b90ec628cc41987c10ae213fc50b416d82da28dc0ebca17006e00d401c87e7132e263c5c88c990d4e1f346c3416d8d362292015ca1b005603462f38a22805700e401b802b144e32b44ae889b006a0342015c02b146e1b445198037006a00e43b186a912ba226c50d811b8bce288c068c583116100ae34d87e50056288c2c1910f1ec1025e33586691a29025619392b881270a2c1428151028e1464036407581121182039c00b105e340c58840719652002c595406fa39e2842028c66d0d725384a468a10809f1a542558bb0809b013452f807514e6025c452404d80ea29cc6bb807514e6013c0688a4314ae013453790b710b6293c1d48050809f01d453980d114861b5c0274051948e046c04a404f94de01360498a5b00de01c40278073009a014404b90391da1046e03a8a73001629bc0498a5b012e079a049c07514e60344521811b012629da08dc0d1148601d4539816d0752291c1bb811b149e0264108416d82da01d453987df00de01c40278073009a014404b8ed101a2290c41488330b7e29dc537894d14f2566a0b6c075191a29ca08dc07514e61f7c0378071009e01cc0268051012e3b440688a43023629dc2df8b97216e566c53c8a6e82370344521807514e60ebc3ef85bf1809025e03a8a7301a2290c04b8a470fba1b3c6bb8c00812f0344521807514e61b3c3ee8955012e025653b809508920de493280999cc623da04bc0d1148601d453986cf0fba3ce40688a4300ea29cc04b809506ee0ea41d983af148e28fc5278449063a11bc47c8d7f1c02296c049d5bb14ad01d603a80d11486085c0eb804f00a201bc0388073009a1fa44cb8b9102da56746958a67045208ac04c8a6f1336215c08d8a4f0626263c5b78241012610fc1b6837310420c740758609148e104c1748a5b01e63e1c51f42e98fc21adc2db409381a2290c04c8a6f03ae1fa44cd88570236293c189898f16de09040498a77105e106404e84928127075c027805100de01c4039804d0126566c3f4816d2732567212bc83909261f240db834c848301d410b81d704ad05b60eb87e9131e2dbc03a821704ae0ba4527804f00a201bc0388073009a024cacd81d700ea085c1208ed117ea1d74a5a809914de1fa44c78b6f01a2290c197843f2a2a0db4722831d082e291c612816d29ad0cbe1748a4f013229bc1a4832f14ed0d2620c886e865f075c6d4804f00a201bc0388073009a024cacd81d700ea085c1208ed117ea1d74a5a809914de30f4868824e85d3013c028806f00e201cc02680932b36075c03a821704823b445fa875d296a026453787e91336215c4c78b6f1c0a51e42ee8a4b07d610fc1f08c3d06561ccc523821114ed090604c8a6f03ae1fa44cd8857131e2dbc120811b149d090603a821703ae090412bceaf1495) (ReplayFast.packedGroup 6 0x250440e885915ea2a1c7b98ab900860c7440f843f1102078c4e282431c824b4445648818fba1f5c3ea86950d26132c01093410ead0b0604d83af0bf61f741608aa7154a2aac53c8aae8583026c2fd83a50fba46bc2e283770fbe25b41d8894301e60c7429c82c113ce2cec59f8b2f164a1c7c0f7858322c233f432b865508161024403892b213d201e0f78c491922420c1a085a901921e32160c31d0a7208841b888d71d9e2c8c81c8b3281370b0404d85fb0a721f743ef8365278d0b0604d80c70b8a20dc40385390fbe1f7436a868b05822aac81e8aa08d172c648648b2485831f743ef85390bf6171441b88070daa026c0258353136e1f5c3ea82210c3a220442c868b163a0b048ee859504de490415d8f6f07ce3dca4dbc7bd25c9026e04d82370b8a20dc40387dd0db6026c11b8539106e17143ef87dd0042012c1a9888116322c946948a8d090a34cc86483330eba3172440c2370a721f7c3ee87d50442187442c89db162a2c7457a8a870c261d8c1c38043136e22043528e530f9e207c21f8455089e246419980ed0d3e30e446d81e318b21a5c12284cb05d6486c24748818faa22024dbc2210faa1aa4440c81f12be10fc22788b50666090c12281e305d61a5c24784cb24352166242860d24262ca45448da30ec6291230ec2370fbe1f7440e876313de2c743fe8aff005a4ab407983870086216425b88810c39026e29c87df0fba026c4d1caab15422a8c81c8aa68137171441b88070a7217ec3ef87dd0daa25041b2809b16762cbc592871f19ce1f743ef896d0b0614e41b287d523ba397c28389d486cb330c4b6409b8fba171441b85fb100e1b5471487df12da137429c881d0ec6544c59487fd0ca2160c0798c6701360d9444c49939d9e4fe204ac0f3070e0dca015c02b012901360268f56931b01345b1405b809a016a3d8c04d0f61003e015804d001d14a6015804d0a511b9e01586e682b70134015815a92ff0134015904492fb0134015919092ef00ac8b94955809a00ac5be40f78056013407b4555805601342aa494d809a27c2497c04d229d12f6026802b0979038e02680e2923300ac02695ac808f00ac0268046922f00ac0268e0a92230134ae14867809a219a319c02b009a18ca450c04d1141243e026802b1cb1138602684e0921b00ac6a348fb809a39b2479c04d1db90bbe015804d05dd22ce0158eb090e7013401588728af301340158578916301340158918915f00ac0268e8e90df00ac8354065805601340324865805601347784863809a00ac90e4139809a00ac09c440d809a1032430c02b009a468a208c04d082121760158ee090b301340158fb290a301347d7484d80564372425c02b1a35211e015804d200521160158b5290830134805483d809a40ea41dc04d00563a5a415c02b1e592016026802b1dbd1fd6015804d1d09002601580088f6f00ac42347a1805621023cfc02b009a3aca3c6c02b10891cfe015883c8d7f00ac0268b5e8d6f00ac0268dc88d5f01340158bc28d1f00ac026884c8d0f00ac026886280f700ac026807a8c57013442545dd809a21922d4c04d10c1169e0268b7a8adf0134692455d809a217229cc7df0fba018a27fcdc10665133e3ea8691099613242678693106647743ee87d7056e0ac48a983e108b21e42267c7df0fba1f540318c0288d31f541acc1b123b90d3636887531b050cbe41986d12a9e172c02583530fbe0cbc031c5e700c50cbe3ef82e98eba2602154cab915422b8c82b8b20851b2ad45818a9d20ae2b7a120cabd1ef62b9c55289bb166d079e55f8aa70fea2cfa0ecc04d00561374a1c80f70fd9075e2c1899283670c9456d4189836603fc097411b88b20f92068c1990b6502bea5c812e8123013401588e3064a2da46e0844f14d2414c846855d1d0a01ec05780ad117e24dc70d83cb05323cfa047c1d901a619a4107401588523ae4019801480730b541544035878a0f2c0b081888067125c15a8eb8805703444c88c4900561c340f3880b147500ae0478a37143600d401c80910066075c1bb8a1b011e28dc0f38a3b0236282c1978a13005628ac2fc91dd247229b412089b9144d09061058daf0d2d075e50d808f146e079c51d85b90236282c2fe802b14561f843f48991189236c46df8a27145e1994146411b811e28dc08d87e90482263a08dc08f06fe28da019ca33011e28dc50d8035007200cc048ca1f0fce263c64c811a80670cbc50980911072286c0158a2b0fc216e401981b70c4617e42d885ad23ba17f407f819f09d60c4424984cf020248e48c285948067075c019801083af286c0158a2b006f188411d4033805628ac50b8091065e284c4f086cd140e4e042b8808f146e289c0f38a3b006e00cc01c83890fd226444cb8c4918b2331c40582430cf613fa06bcf4501ad024650d802b1456199436286910b2616340488f0103c6075a048c32f1426286c0478a3706ee12dc5058395072e281c0488a0283af023c51b802b14561fac174898f140e2dbc5ad81d6865f023c51b8037006a112421888df13362d3a174c08f146e00dc0198c2c81a3023c3f38a36812300ac51586650d9a023c51b837f141608248be408f8122286c0158a2b011e280c8728a070b921f7401b8033006a3f9450980d122d63bbc1bb8a0b1ad6321c8af40d183ce28ec048808f1406286c0158a2b0fba)) (q (ReplayFast.packedGroup 6 0x31c13448cf8cd219ac06948998e8a1a62440c1eb0812374a42dc9e70ed627aa0fdc1fb10a921665a1837f15810486090811d0b292116253880a84d309a45a1483f86fe30723fec71d0e3615ba3efce7d29e62ab23eed4b90b61080e10190108f6b1f3c4c78b6f0712011c422848b0d6d14e676788d689ff1e3435b43539572160c55d41e797223142019c837076206fc83c8032805b08dc652802c812b025411b8352812b079c3ef8539012a232c54f805f09fd17c65de8b6f1e55150e1218245053b0a7445944cf9272269c2eb85d51b8224421a9c7dd012a2c2c0f387df0a7238ac025828d0b960d4a242d2351afe48da197c73f0add0a3654f8a85160a0dc457941e7812a481c3ef8b050a72319c58341778d5e15ba0b6c8cb1041026e5908dcb241902563ee87d50b8a026c41980950da2079c0b6817702ae3cbc8ee869305620cbc3e1417782da079c04d80950da220cc2e287d52a9e3cbc798416d851a079c04d88330b8a14e43ef87dd0be242dc26787f7044205b455c8a7d156a121426e94a482db1f7c29c809503ce0a3404d88330be2171485b800b0a86133c3fb86d110b60ddc3ee831d170e235c46d8fe717220ccc0b6817715ea2bdc3da95d08fef2a847628a9714f62a744b98d7328e5150e4db8aae899f1f743ef853903ce0a3404d88330be2171485b844f066605b42a184cf1266257c31d817715ea2bf424286590fa505de0bb8aa114ea2c6a31dcab9157642ac55a45438f9e1f4418e8ab915762ad48d3860d14a9133e2e2809b216e113c199816d106617c414681e70fbe133c56086591b65133e46f88b50b8a026c85b88330be20a3404a86d110b60ddc3ef84cf15ea2a0c54e80f32b65133e2e2809b216e113c199816d106617c414680950da2216c1bb85390fbe1f740bb8a871542010c1108ee9048505de24284dd02ee515ca788659151d05de26e8a7b155203cc32c889882db079c04d80950da214e43ee816d02ee3aa44e284ce851b079c04d80950da2216c1bb8539106617143ef87dd0fae2c645928d290b06150ca1985f1216e2a3455380f3213e34cc499833311be17e490d8b89087e461c76941e7812a026c3ea85fd0699025629c87df0fba025458c8b2503ce504c63341e78fba026c0f382c1012a2a9c419893b151a0e1c3ef8b1901e614e459287d70fee4b2c57d80c5008609767f9909e812b026c0f382c1106624ec29c87df0fba1f5c14683a504ba08843fb92cb06aa078c7ff863b15ea2be454184850ca20e1c04a823f05d6123c24b843f032e2e8452083e7066502563ef8af50fae22b445594c516de0ccc41f80948c77026c0f382c10fae0a341d287f706aa3ffc0f1825d044220cc49d85fd00161f7c3ea863b162e2c84543865100860e1c12188ad1156322c5de91230d4a41bc52e8b1a8fef17e491c463b844214e43ee848506e22a24545860d1d850dc626e822101e60e1c6d1904112661f3c84c425d8136079c1608833127614e43ef87dd15422a8c7628aa5153a121432884dd14aa4ea412e875d066611a455442c18dae0ea442d428d8a721f7c1468a9b06e22a82146c09b1066079c49d87df051a2c5c5738a8b0c6e2be2146c7dd013620cc0f3893b0a720a341208adf1bce2bda146c7dd013620cc0f3893b130e002c29c87df16422b8c4e994070eba11a446783328483194424284dd1a82257444d8da31502379c54441e78a72026c00588330b8a1f7c3ee82c102ae17c412082a9051a079c3fb863b15751fde26e85391ac22a6c1b8cec519990b062fe85f923ba026c0058539106617143ef87dd05822cfc58c8b2f164a34a42a18abf151a48242c180f306fa2ba485b8311154e07bc57d8043213e34cc4c288d112560ccc0d380c5126e31a42ca8d710efe3e72160d1dd0526026c2e287dd10b20b0423290b70fee18342c187fd063a3a641b88a83151629ec26e865129e10dc618e80f3110219443e9893711be24ac1b8947304422a72440caa528ae2be2160c5c501364774149885900161f74160865129ce2cdc573920915150b063a491dd013614e43ef87dd0fae0b043fb8ab3150218342c1831d222a224421f93871272366481742c1801611241608c6715750b0622482c118ce517a160c4491aaa0b0242cc00b0fbe2c5c5908ab9150e0df442c8ae308921fcc6aa8403021a24f242cc37d0fbe1e4c23290b70dce2a823fec9c729ce29f454b80f3070e08843fe88df06e20dcc193832908ae115441e90408ffb257c89287d28fef026c41985c50a721f7c3ee8b23164a2b9455d85f1216e3a64a2f8aa30442264a3f9cb2112a22ae2160cb3f166e2cb456386510b060c7481b8d30813714e43ef87dd01360b042fd8365260d1a2e52481088583026c29c87df0fba1f5416086d51e62008430ec0c713010b0604d85390fbe1f741608b1916aa2c72160c7dd013614e42e287df0d160b0430e8b5501b918763ee85390fbe268c42c861c8d171f7404d85390b8a1f7c3ea87f30fee1ff42fe954d2042268c063868b103a216611088588ffb1fdc3f987dd0a721f7caa780dd16aa0b06a098c671649026e29c87df0fba17ec04d83770fee0e941d783b105821ff43458fa50eba031c62e83328ffb1f743ef8539134622043b18f35163a1ff4a2b8afe936f2c845818a9528ae2b1a440c7dd0fbe14e44d182210fae) (ReplayFast.packedGroup 6 0x12424a9ce25101d164645c86be824f164409348eba26649a44d385d311210026004904691a7269c6df4801808e1fb23a7c38515d9139e2738e2c84830e54120416b825a05ac06143a98bba231a1a3c85d126d09060f78c0680e31d3c19983a915460e0c59187e5100201c459688d315ca0904a408aba84830ea44008b2911a62b94419874f06662a8c1c18b23012a45a414d8b250ca22c1c12094cb09a60d1a469c801160e11943f28071165a2ca43a7833307522a8c1c18b23012a111c09d8b2515760fe44bb48018f2602544698b0702762002469c74f075231da400c8eb151220043a7833307522a8c1c18b2315ca34041cc8929164e38bc46948eb8f261d3c1d4810918ed234e59683f311a921a67658b26900302544008a3710d22cb4400874f06660ea45518abb1fce0c7c46b88d3165223ac5448393160e1d3c19983a91546111c7b348eb812a3f9458348d38e9e0ccc1d4879303bd21a640083eb0e9e0ccc1d48aa307062c8c04a87e500e210a47c88abb164e07bc6e8895311a637bc1bb8393180a172c544480187d61d3c19983a915460e0c59187e515ca3404400807120b624a447c8b27119a23ac4ff8aba90030ea45518ae507021d3c1998d0107d60e0c5918095165a10d446a8b2910660a6c8b48b2504821944a6584d3199e1eea3a7cfcd165a21a455d88010e9e280c90d497783de0c741bd833d1bea32443958976940717e4583474f94061d3c52287371485291e5e28b24948b0e0c1d4874f10d2280c7e68b2d1576200451d8a43a3ba2c1a51fd2d30afa15fc60f8010947701ac188828519da4bda501c3a915463f345968383164621a455d8b29209e2b94501843f08aa28ec5448fcd165a21a455d83a915460e0c59181ef16520dec18e874f14f22c94336809513be2bdc58380430b8a02ec1a7945f093230e44688219018a03242ca87a11c6a1d747f44a3b906e06fc8844a039f9a2cb44348abb07522a8c1c18b2316521c7c1bd831d012a280c2df884f1e45280e7e68b2d10d22aec1d48aa307062c8c0f78b290e3e0dec67e84090816413c572883713be2c545018a89037e0ec4248804b08b64c2a501c1ef12e6235c645867f0caa201a434c869160d235638f82f720b121a643483ab07060ea43a7842f0b8a00c446a8241962a0ea4551838316460a6c592824115ed23561c183a90e9e10bc59483f1140521a61c1874f16463f345968095160e17144018833165229e41f88b24883b0fac20e8fb71c4d10be1958095074a104c46a93e7027610ba3a7c09510d22aec3a78ae5146f04ec583474f90d22aec1c18b271f9a573c59683a915461d3c592829b1652031c6c48d6490d32c9c1c18b231f9a2cb41d48aa310d22ca49bd894b177a28dc53a8b24946f111c583486987062c8c7e68b2d07522a8c6e88b8b135236fa403c3930f9e195c403480195ca0e0c59183a90c0a2a8a3a7c76b146d13863b386be87532c1c1c18b23012a0ea4544886921ca0ecc59286d7165220a466943a982160e0c59185c5075220cc414883716522cb4572871f14f22c948628abb179a38e453880ef226a003a1d4c5c507062c8c04a89df10061ffc57b83af07521b5c3678ae5157602ec592831d162a380426e84e0876702541d991928b8715bc89e86ae87bf12c451f43838b860e0c41b8ae4824f025436a83df075208245c288010092049c777917b24fa0d747a2955b0d2a0aec263874f0ead18de10b875d23890e0e2e1838310662ca21c1ca3708ca18dc3c98383165a02543ae80c70ec6199c59286c71dde1aec55d8217179a3a8251bc4652ba50e0e2e18465070620cc5948a03979a33ea1c1cb070b8a45ac36386650706170c4198465179a0ed450185fd2041280e51b8b2890a727148d2480184121b541d48f8d2aa90e0e58380952122012431b8b2d0706280c55d438395120e0c2328bcd012a0c749048b150b763e1468946379052170e51d8853164a290c4298b250b862a2451d8ae5012a2cb45228b290da220045238abb07522a8c5258b150c6e2bda525c095148a2ca43689066948f2a249048b151daa2c1a522ca3b15ca4204429cbd70b8a2c1a2e1c8530b862c92429c0952a7a2a8c51d8ae5089208845218b2d1d422aec42986d1001a2ca2521cae50fca00340384a419ab20cca2e1cbd70b863aaa51dc09514822ca4368880107622a245e78abb14762c946158aa315ee2c1ca2b8ed51629290604a8b07027602545838e871476290455d809518562a8c544839314762c941108af7160e515c2e28b15016e3fe426480eb099a457ca108b2694833adc19948fd812a23f251fc4e727f928ee363809518862c1a51bc929164d06d6195908a81f706d407d812c94670e1c5c34a2fa60e1824a984a2b81160224278801b046927f62f18229045627f4008810118fd289e6d38a94944718249bb4a1fab723fe22a3c5471df2049250dd0c91571285e2e483ab18dd283650685129427199c810432d865a3842507c3a724ed05be046808902dd283648d86be9417037c1d38209088922662658898940f02542e2894694071644aab49fb812a2f1a21cc2b5087127c6033946d05622eca2c8c209218a0ea46ea8591088926f643d85a89377038412a94eb00d9264e0d0858092bb16e4590493b8ec6283440e491197ee202c4d38d7d18f634ac1af87e884d3)))) (q (q (ReplayFast.packedGroup 6 0x25485a4641817625b22f1c157140e178c320864f8daa28143338f308c8326ac4e946359fce34322f1c1570bce055c50385c5066e025440483831a264c1c624860d04660aa21d2c4491d410de64f48ffd0d5d055e5858ae110120e9433b938b1a2626b442b89a71afe35446aa895108920de40ab8a1515090e965798b09074a344c4d38c231616053458380950bc6251c587876320721c446ac8b05161a0ccc08f8556874b344c4d38c23029a2c1c5858095074a2c24579800d161e251c2f1c5bf21562c121d2c9a7129e2c2c4eb88090cee29e46c6938b153e055c5428af30806269c4669203071e253c6c68651135a215c33e88471a9212ec0f881e90e7e230460a856e82633694a46409f906e053443580e5012a41c49f383a5206a027c098863514063d6a04fc35d06aa027c7a243cd9c2e1aba052c0a506dd014604a86cf253a01420e0d00f020249444bd83cd07c902d60e086230c9a065405a41c1802218840e045c9802215f43109094886f025421b4557812a16fc4a3866700420d3c1ef879a8a4f319c54345158cca1b1c04a8e9e891319943638c45091108ce18e84492a4d08c6118823305c60b9473044a58f6e21f2093c7a9024d0ec64e283e48303031c40e4145828a222c35f41739bce01c204fd0ff00ce05ca00ac031002a027c0c085fb156e20a47d5800b018e29020c0c09f002a00c40c0833300161294a8c93f10761129600580952a3256c20c0c015013e00c425285fb16120ccc00581810763031c6ac41818666145437183ed063e110c23283b1150a2c141c790f711ae23746bf80f31922238c64088f918ce31f480281808a2b0ec441480950d8216fc401833708ca0ed43678fc2894b00c40058fc4813f0054018800b0b3e007606389d2802b00c400a85fb003a027c18e8ab6813f027c2fd84a515c238ac02f8514894b17ec84d801d16122b842528ab68a2b002c2cf80c7213600741d88829012a1b042df86db100640c41da88171dea10fc22c92510a290056018800b1fc6004c00a89a501762c2228acc0d0f75005601883331fc6004c00a85eb00e20ec44d28abd15162c5c1be93db01e62932244c095172e1b1c6218e9e802b17ac04a813b20e204ac8398e2b09120e9404a90711052002c5cb8641002912261d88a8b162e342469987f91549004e2f580711f220254009813b20e62c1400580c709120cca009c5fb0cee17ac038800b1f22031c1998829012a2c3c55b8b0d00260c7c32984a51c5616fc4018789075e513433f894b07662092252cf91161a194c0058b0f105202547ed8937153e255c1d7886b100616fc62844898c1a35ea1d8c5eb001603742528829012a41542e588030762047c244906322d201c428a859f018e4324812451580e20ccc9c3899d0339129641480950b96200c1d8800b20c645a44a48bd71d350ece5d288750ba2183a108c15107c505be23790851c2a052625281ac806300c458940639bce2bc2018c16f160614542dd89fb0dae018c5818515029216ec0b783b30a7217e409284d3012a20cc4018dcb167e2cdc3288a95155e0e1c110852704220c9456e80311a824bec4af882311be182477283728a73151c2ab452787662cfc1108149152a0e1c581851500c62cdc3288af11a9e17e446d81251722134c6a0451580c62cdc1d98b3f0ca2052454a8b210a2a2abc62383708a2b05bc284c6d70b8a27ea1d9c44702df018c05d8b4902922a540318b37012a2c841d98aaf02de119409d8b03158e3da464f804301e60c744688c39019a08742f3807118ce26146358457035e1296343889682df05bc59043b396420ecc04a86cf188605ba1d9c5e700c602ec4a042b38ca231846c04149829243941d986d7023e179c4a04149812a3f940a4810904232bc45578b3f0442018c59b8ac722e23d945814149812a3f940848ac7063a2abc1bd82110d962d240318b371ed21724085809515e2372c29382f7261e19b43b6834f0802052445688d711ee3924237821703063d445909087121d05263658b4900c62cdc4fb80951916324449a8d9506821f340628595097228a477d86b30e1a24bc7a8814910de01c43de80a70bad084655785c900c62cdc04a8a2523262bc46e5837707562b1c7b4831d04222c841598b3f1e4632446ca89ff0c9e2b741a785e322610ace18e8539170d084604a8a2502df372c2f3920c80c7025410880630d8e199458982b31dde42447328ebf099205bc8b78ba88567018c5898a071692084459082b30d8e14242e2916b0cca372c1da920d12521294811450984222c840318b130566281c5a486650d8e3cc46e58c67165a24a4252d3471689026e063881e80c70acc1088063029a026a031c21100c6281c108894085670acc59f82111f821ef404a8b97155e12943688b131fca04ec01644a5812a2e5c55782b3167e08440958ea3136d0ace04a86c718862c4a108c09504222c4c04a85bb056641cc621811f106e14243638ef50d0a3fe42c087da85670acc36393f68567145408f8a4b012a16ec6e58a4f18fe48cc79391dd29b64b342528593218a0acc8fe4a4f8c5e3b5228aced50c5e48cc63f8b49149602542dd8dcb1e4e37840809251079a17f4494881f168a1d7428a4a4b8cce1994a3a42dd8a4a1c1a0edc2dd03b52916a1c87ea946f19a4256869094073d149918c19277e) (q (ReplayFast.packedGroup 6 0xc7484686d906da1adc35f800f01d6085c5f08a3901ea166c49b81cf1056198c1138499046e36d40628341160e078c12f80d488bb01c4595843f00562aec4c78b6f103e20843b48609063a423436c800f147206fc521864d0b8e37ea16cc0711656028459682d913f50286050845d0daa2ca222ec43f28360dae418836a814310fc22e85ff01422ca46878b0681431e4c050447588b22ed222ec8310afa15ec5948c0906d50b6623a8481087e01c459582a116520b64591845d1b622cb222ecb2906d724a422e8b2685b30a8459482d9087e2fdc592866506d60c34521450395a21ea43f5436b903e28c448f42a18622290a10ec071165626140d7c7e9031f26446248844805701c45958511130a00ac6cf405586260e84247402b835e1d745b48ad1082601c4595851100562ca440f843f107226143f489971722015455182a1031e06dc54483a3092101561d08054831f01c459589850fd2265c6638c59131e00ac0d7875d103e115440e818f043a2bda150c77f0f02200210ec0431f061194439836b054222ca0d7c02b165220e4288898500e22cac3f48991132e263c4cc8c49198e32040d7821d1f0e2a243d389ff0ae22bdc02487bd1546010c28184d31b3e1c3451f92b3034e192431c811901d616bca2f49ff80e22cac288898500562ca44fdc21525a520065928a75164d08761f59239101a15fc38692d2835f01c459589850fd2263c4cb8c5900562ca4175831315462bdc10e81af162a0dac54483a3133a2c1a1b5c0711656042c72680f30f4e078c641832b08264f2210ec02b16520c4c025830b062201c459589850fd2263c41c857d0afe004491c806d036e335c3d3814708b631c20d7c02b16520c2c5cf859715ee0c4c55182eb00e22cac28889850fd22664640899718b2063c23289df212a2a2472680430f6e085c10e8221001e2c941b587e10232320c8e28163164606bc0f688951b3e1e3e39485a6831f01c4595851100562ca422b8821031e207c3ae8e17162a05fc4c287e9131e2dbc534837315a2085c400878f00221164144909c900301c459589850fd22644624881f0eba2c9c7ee8b250fc24714422478f80562ca422b88210c12385c58a857d212a2a24046818f130a29a4568841306e6207c3ae88390f1e2c941108aa3062635bc51f81bd049d00ae0158b068f1f19b470b80ef162a0dcc3f0878e8057200459289ff13f610fc410860915a2116422d8011257a2a240158e1704762c52015c071165626143f4898f18e644f464c8b6f13be003c35b8b8901e600ac26a8af693ff01c459589850fd2263c5b783bd14d21e9c07583a3037e339458349fb8a222b444db81b5050a290a4dbc071165626143f48991189236fc593480180e22cac288898517ee1d8c40e81910fd2265c5c88a791646277c89e8eb515a22e8c5518801044214ce2ac88728307060c0d74511965a3e4459389a5164626dc387865300e22cac3b087e71fae264464588851a72183c37989291aae08f4299849d0a220b2c48d884a936f2cb48638b288f4f2b445b7807116561e9c1929052930b01c45958377127e2c1c4c28ae5136e2a8c1cf8a89037e171c0258da0936f24fc583898515ca01c4595838b151226ae06f91dd084a283a4cec1bf0b8e17e46d092391ade012a4c2c071070a2caa02ac75d00a925ee84b86ae929319444e48954927f01c4595837f157524e633f8339101923be1899074841b01c459583371a420834572831310724acc6348bb7002118661c28db0872301c4595838500e236c4595414587da0ef40388b2b072211946808d591aea31cc0a2846d08d6061c1638687127e24e44778618927301c46708b2a828b0fb418f88f911ee2334471833f078a4c24166818b014e057c0a248ef927223ba4a0c8c105f524e60388b2b07222b4418f83ed1322324419f899b10ae238c2328d010c2e11ac236930902c621340538f4c91df35d4568462b80e21fac59543318c56016c4778d9f081d097e198825e925f2c4c5888d2115c11a561d08694921f077c54b48d18ef61f12467c0d501f5211e3328f8b141648ba0cbc313091e014c88381970f010d467a287f0820b025462085bb016e16541a88104905312ec33e48238cda516a40bd35f29c500ee49c89a700751fe64eb885c8f7b15f42bf8839293e48e40298197037a328caca47bb873608843f48b7108611ede1cf8f088f5326447f3886315751e9e5448ad107164f6c22783251f92003a34acba30412490c8fd86951e8a132425580491826338c3ae8cf88edb233c93e42a985520052373c07b118d1b6e06d88cf17651b5e1d68cb68dab4bb470746c1862641e2359c98f16de264475782190121178e41c86d306261e9c8834383aace50da129c2a915d2055c2e286b315360dec1298793140e2b9c4bb84090dcd094e15486b3063a055c2e28337012a202476c8f1903be207c199843f0bce0e0c2f18a050cce094c26684c90bfa477434b8285184e1c149c9815884a70a2c725825319d91ace154831d02ae171404a88090d0a3b6432785e30bce0e0a2f1caeb1e322bb457489cf278e183457186590c12184c30888d30b5a35f444884d30d5616242c5855c8553055c2e282a9012a344c62482328553055c19b85e700e2178c404844918ce0aa22f1c1570b8a1a142f180bb0bce20241b28ccc8d0b) (ReplayFast.packedGroup 6 0x13341e784378062171412991af086e3efc68a4473812a147c2af847708e63ed228fc475012a33fc339851f07ae1c2c19885630b8a20dc992455f851e08741f343cf812a0cac67f83cf0826472496543cf812a0cac67f8f7528b637b48e480c3033e157c4e08567050a0f3c8604567984a1c1c2a590f88abf1c04612853d21f1097e33a825e8a2f43e4a9b4511888e02ea281c253156d13e65c0806c8943033c1a1448386662b6a240c50f0a160cba23ece4708c1117618782bc883319d48b24147907a0c8c0a340a581520292002cc73064a024400287f4880709543449408878719a4825439186461e321b1c7e10d710b6e89e86be85b31a94354865b09c50a8622a8ca68327104c195835b06ae0e8410741458326124a022c6af008a15e2038c9190d4d00ae0158ae5160e05140388b2307220d8a038c071165605143c9802b15ca112458382a123e62b445fb8b25103e1d7448f8a050cca2c1c12dc705043b0a148ee414580562b94594821d165a439c5688145218e2aea10ecb07165247740388b2b00562b941c28b0705b20b6c1f5840315760cac1e1821d04b60a148a943c38656019c035875304163644990825517b10b6e0388b2b070a347a16cc071165600ac572838522962b4212dc73700d60a140d887070fb219cc292808d17fe347a050c4031d420c748de402b814233a401541478b0e24da015c147165202843ae8071165600ac55d89df07862cb44c2825b0e4e1c946ec85a7103e02843ae814707862cb4594825b0e222c9c16c82db08321c9c392847d164a1e1422a8787002205fc35f881d1fc2170422e447d930a051c5948071165602843ae802b157611944ef8bf70fd2207468f8191132e102c6ef8b910b4e15bc461845510961abc3d1855904423f7a22ec75d0f0a004422a8fe90fc24532215c06b23b9106601580a1028e2ca43888b270e3e10642158a891646199c050802b0c7e117458391dd050a4dc41f28567219613e216dc02b0142051c59483c3165a096c3888b270e3e2c8c333841908560b6416d8a8908ba2c1c8ee85fd0bf20a149b883e51806159c865815929ca3c1404481b7248a31a222ec071165600ac55d83eb101e45e44d342db80e22cac01580a1028e2ca41e18b2d130a096c3888b270e3e2c8c20c842b05b206fc6d486670926124416d83ad211249149b8856721963c12215c43f08ea2fdc3c28b248833261459480711656277c28143c390620b64707842b10310b660388b2b0fce1c3412d8b2d028e2ca4050875d00562aec2328991132e0b646458ddf037a2db43a68b27164637446ab89290f161e748968191058a1b9c7ef42d98e1a096c5968831028e2ca43008e0f16da54246a68b2684b7261412d4147828e0dac16c8b2c86d71804644433185ce068c2b6801085b326140a3870d04b701c46cf8b2a828f2bdc0a3825b05433f34596425b80e22cac59180a10eba26143f4881d132e2e4412d8b250ef6087212dc81f03221944a3b901b139221ca0a3c147134a2cb20e2c313038908365348fc901da15720a3c147164e20e40508071165600ac55d8985041a2c9436289e10fd226447f38ad10cbe0a843e54259863a414a106c98500e22cac3f4865901421d744cb8b9113624b2435184db103a207c0e7c191059e21ca0a3c67710721e4c0508071165600ac55d846513be1b8c74a86670efe2cb40db89850fd226446248fe715a2116c40783eb0816102419884931c9614b43d78311041a1a4a050c02b1576028412c8b2904b62cb416c83c30bc6051c59387310cce073c4c88fe715a2392c61e8703138a024c1f1828f16ae1a5a0a3c1cf06d6051c59280a104b22ca416c83c30bc62a8c1d8d401132d051e050825916520b641e185e31546096c596883900562aec0388b2b0d8a27843e087c30afe0c440368feb15a2051c1d88f008787096c596821d00562aec12d8b2d014209645948b23039e26447f38ad1132e316416c898510720dac61e83c305120a142be857f147e004403682eb06261efc0a38aa307c607bc11f81db0fae088452343c3987a392c59180710f821f1c175831315461b740f7823f0cda085c381809307c61f5c14784b10d850dae12d8b2d16ba073a16cc3eb04b62cb44c280711a3e2caa12dc0a104b22ca4a0d88390daa096c64487b91cdd096e41c91b50f7e0c0212cc071165600ac55d879304b22cb412d8b2705b20ef420c89a51646194c387891f078635745cd87e9103a07a40f88991110a0dac8828baf059615521e1c02b127d0b6612d886915a1096e12c8f91165909664db80a10056277c0e789910f5231245688e61109e1c3438f8b230cce1c0c3828289101e0fac04983e3051e28dc28f8b5700221a5c0db8c2704b60964246409385120a1404980110a2e47341e141cf930a18aa050c071165600ac55d837f00562aec0388b2b01422cb416c81cf165215f423a8fef15a1073e16c857100e22cac0508b2d087e00ac55d89df0f262fdc592862b1322265c4c787a9198e2dbc568881f125220846398475123e1da42af857b0cda0c7484686d915ee28441b686b7001e167433b859b212613ec0e784a10cc50b6623e80a105b22ca422e862a88fb01c459580a1165a10fc0158abb13be11f4241883916522fdc592862b1322263c3d48c9116de2b4440f8929104231cc48f87690cda))) (q (q (ReplayFast.packedGroup 6 0xa3c04a8121286202546208c43076904862dd802900420254add8f130062094c06cd1a7095d02e62dd802900ef02549ea402f8b7600a401780b9017a2e3a017c095231500a609080210052111c06385c501b201dc017848922d60ed40838980805f04840108029088e031c06c80770a2200ac50d802b063a20748648d091e222c6c5508b1d005e3742090c5e70051036601480d9021f179c01540d98052025409d84470042510c2e78609012a00a409d84470042031c03b81091302207c4418c7f047648cc21f80bb201e477433286c7083603640e040778052417c03b40e98d9e310a03bc07701d200a436790e50042012422380bb110619944fe8f310a9610e43ab40e98052008422380c7130200846af4077805256ec01085eb00161872014c02915c2112407280770d9630440b6407780522b8400ec021003900a601495cb0052017c54f8021161a03940158b0f106e16fc8398bd7156e2c2418e8dd11aae194c017c3b3129500a60728021161a00a414d8b0f1196355a014c0e51c56017c54f8021161a2adc18e85151612194c7ed9161161e01dc00580308043025401780e50052199c01086c701d2043c02f8837186e311464d410f805e2b8401780e50056043c01480210d8e08b401780e500561124019410f889200e62df8032804300a404a8ded004200bc00a8b0b0052039455b8157007202d42ab81d4816b20dc47e4039812a251c3688c0f0b9638ac1464021805200843338015005e017caad8502805300542cf802f012a00a402f80392716055c4198e03156d00e600a802f0052017c57084490cda0fc455b8ea1042e4382019cc67160900a600a802f1612039404a8a9f016a2c2c0908b0f005220dc570904f028900a600a802f16122a7c07280b516160484587871f0cda00a43c28787049a00cc01c832b085e2b8403a82f7083900e61268015005e2a7c0728121161e1c7c2cf8ab7289a0dec8278cfd15c20fac23a81b7092637ec18b4033805e005405a8b0b00521e1c3c2824d16122a7c0728121161e1c7c336803920a22adca26837b209e33f457083eb08ea259a014c02f016a2c2c3368b09012a00cc145828903b600a435d802f01ca048401c8289002a2a7c587871f0cda02548288ab7289a0dec8278cfd15c20fac1a787db09d20f5c619824c806700540178b09153e039405a8b0b02422c3c38f866d13ae167c382870b2b4214fc8e78b7f0eb63cdc14982b515e6085c0a5837b209e07bc5708cfd0066102c5428043021e090c851867f100e22b20a5c02f012a05164118ab6824319b404a877b10661b2c67786b902421aea05ac015005e03942cf802b012a1a6ca578833028a055c5708ab70892274c8b48c670eba2c142df83190e6a15fc3e380b505aa052a0a2c0150b3e00bca578833161229e454f947f13ae11942178ab711fa5134579831d06f625dc542840b0812010c0878fd9187222ac0778bbd100a4552090c1db239e1c2a074c66d051242cc2c780e8822312f435f406f83b649bc1f24029812a00a435c402f812a3dd4088802f069e0484073806f02a200ac336877f099a1d7415c9227130104460178111012a33fc1ee90d1005e025467f83dd0ce6051438484ad0656171416e8594828b00bc04a8cff07aa0f74090806f0eba0444868854b00da0ad40ce85e7106e05140ac419d8bce2602017c06f022200bc37c805d07c900be04a811100de087467f85fd05d200bc262819d00d90ba604a811100de08742fe8cff06560b76062915b012a33fc195812100de1d742fd8f711fca0664864802a857343244b641218242098e03391dc843b0a3c37e834e824304842fc806c833b1f6414784ad26e1048604a81110b760674068821d205e1f641479371233e12c42d985ad0f3604843178802843b025408885bb033a034420a842108363dd41ea8cff120e05ec21b40d1850a0f841f287d9051e4dc45ba84b101a1067603781110df2434412790490175066e5cf85ac83331fcc571411d8b0654042d0406f843a0444730809500de04743ec9569051d047667f80e707d101be08e80c50056044404a90d10b26052c036819b05762db4127904907c20f9401887d9065606647b7870b00de3f94675851f289e06720cdce61187a1c1487c842324361f6433980b92255047608e814b8a9614f4383411d8222434408e922724360f8461e85c5051e093c5148594823b0254036811d069e479c0d88a29005d0476088806d28f639843ec86730cda199c91884368223025408e83d907b6066c67f826301ce052c08889c105722db4301916705b90ae60889167022204741ed809507b233fc13180e70172052c0cd89c10fb619b448383d105d21c1c2a5806d05720d6c21b42e98a7a1492088c095023a0f6413187db0cda33fc073802b120e052c05e80b907b60f4421f922708ea4b2c1748111066227741278a3b2a3a1c1a198cc6712d90ba6913843f0eba0cc43be8c7f06ca2092131c0951ee9047604a8f75079e0254239847719fe19cc1eb82e90b76117c4e0870b095a12c451a8595246616cc131862f023a26d2174c5fb012a11dc67f83d70ce611cc2f3855f05d21c2a2afc03108ee19cc23983cf0bce10fc25685c5146a1654062819d8056067428fc50704a625442238e8d15ce2bb4571871f0b06183472f44778bf611cc04a834f0cda) (ReplayFast.packedGroup 6 0x11b4495831f0552275c4fc95cb160a31cc4898f930d6e0794064810d09aa1e32014c021002a2a7c00e833315c20fcc2218029005a2a141cc809b161e0bdc235914911ed026e0108015153e2b84014802d150a0e642df801d06660fcc22189d7012a0a6c4a3814d16162c2401594c913a60884a3e8d7f0eea33d447c872913d2245a016c095023e20cc8b4402980422a7c570838100422a7c0108015003a0ccc57083f3088602549d2916910662c3c46a88f516123bbc5854021803a0ccc00a80950b8a00b42238a07106614243ff880306ee00a41d593870042026c46b8d7f1916312447c8dc118e61824a7d802b1a1234a4306861307f619445508ae313b62bd45438d4907e6245a04dc01d06660c948698a691e1a4eaa014c5c5012a00b4419880306ee1ffc00a844704a6142400e8333157e2acc221809b2266356441089a7234e1824611802929f618ea04dc01d06660054016844704a62acc22180951066281c28485c510060ddc25385e700522fe2016c09b018e039400a801d0666171401691a1270e02548488749020a3c8c7f393b118922024327937c805b026c06380e50b8a007401684c121ca4e1c1bb80bb020b005400e93b110120ccc5718ab9150e06647f38d43021a36f2072c5c5002a202404a90c5170a1902063c01d270e02e204dc0e50136179c0b9409b813603942e2801d0666005404a93c5018e2a8454b8fe70465031e00e8333002a039431a8ab9023e2eb400e83331ab600a4560409b818e285c00e833301ca110c4c38105163a00a404d4105818e171400e8333064a285c4c3801501ca0fcc2218095020a2a840148f231b722aa2082c01d066617f419280c7142e261c00a80e507e61f9482d88f52b7e2c6436386651ab2408413440e58bce00ac06385c5003a0ccc04a80e515c6047c9c394bd03be1b1c33288831b9e49fc25940e595360074199860d0b062ff450b8d331501031e00e83330176031c5718a9b17fa042454080dd83ae043a063c0c701ca02ec00e8333002a110c1f985e7005642c455088d5162d031e05d80dd018d039600e8333020a03945fe4105803a0ccc1c0890f01cb04244c340c7803a0ccc00a8c9711ae00be62494d8805b00544048253235d00a601085bf012a02ec08f8667005217f48ee806b1e7a408499d86c71ff228bc3fd8dae80530074199801503be02549d88a97156a2acc5ce8ac300860bdc221846b11f232ec6b58d59042e1d746f48f34804302542848a07088e007419980150b7e0c942278f23189217e49ef8109024a134ca4b801d06660c944048c5b266a52c454d8651044214ac519401d803a00a404a801504a620dc010805f075e3ed2010c0e50bce00a400a801d005e0084015802d16322a9c2c180c71ae2129c8b08b2e818f00a4017802d1a52025400a801d04a6039462180210da20602016c02b012a00a400a801d04a6039462185c5005e0084016858316362a84a7c82b314ea2c5c36881ff163900b6014801d063a00bc010802d1ae221c45c892bb14ea2472016c02b012a00a400a801d04a603946218111063a0cdc01780210da2031c4d1802d1862183432c8b1a81cb0444014802f01ca0412088c01d002a00a4129831d005e008404a8fe501ca017c71592c72b3e2c2c6188a9e803b00740888ab315c20cac0a2868b0241051600a801d02222b842e28ab3101200a404a82c1170a3b62090c01d02222a040148ae9005e2b8c54d81210056160c1b88ade8243007408885e715c104460178029004202d40888ab915822afc55b8dc30c1a043a088c029005e025409d80e500be0416715828d1615007600e80e5005600bc010802908ca11246339406803b00740058031020a11940178029004202542e2825310661a1437f8449280e3f745608aa9122a39e2083c59104ed041601780291632040e22480b998ce043a017c029004200bc08292b7017200840818029024250b4082814515d20e0459c87710ee6504c005802f10b600c408385bb094e35c404a884f11ae23dc7919211225e50dc194860918fe03ac1b9896f0cfe19f411c846f210a061c0884145817200840818029024250b40828107005e002c01884a70ed60884575942b109e0e0446b83731dce3732090c105020e00840178103001600c4253812113a62dcc5754121820a00a4a454105820e040c41a8104820f00840178103001600c401480b91ae2567c5868b0b153e2c246c0936f12ad0416081802f1ce214e2081c10310120052081c02f00524e2c01780ba817300bc05c85bb0d0a02ea05cc02f0052025402f80150b7e055c4048ab72b8a4e2a017c02f0172017c01780290042025408140b9805e00a401080950172040e00a85bf128e2c3458592c7153e2c3cacf81ff1b0102e601780290ab6177c281803080ef52e4944402f812a00bc00d8669099201dc50b9091020e3b0203bc5bb005e13242ca8a350cd2008404a915b069a031c03b8c4d23c501de01784c9005219a404a85bb146a16548ad81052b8e022c51a834d065606540d091dd23e21fec920402f805202e401785df021201dc081808b034213c491940778b7601da017c0b90b7600a401780b71ff2287c081402f817219ac8ee8201283a0a0404a802f0052424417183e505761a4c083c6d1020d02e62fe80b9274e17e40368f7d01724e9c2dd85952972)) (q (ReplayFast.packedGroup 6 0x164c1c68d8306224b34025849701f604ea282c149043a132c90d8483021e14143728b688a0b132c2fd812b2472047c90d84831fce255c46b88390e1a3704304860d024a141407585b10b5e1f84269810516f235042b58f1502ad14168d88a69042e0ddc12686d30626141210ec5fb043902ee3f09000810b0c4c05d80848a370884a7745158cd637fa083c2cb020d144633484c90d21142633286c9114d1086633812488071b4c1048bd908061a621f8c42107e1140e0ef881e89d30f0c04144c18d8a1302273cd5702610fc61f8806c898329d408243e99fba05221eac3e907aa004225ec81907e2302209cc78d027112ce6ac814a8963110c0a484af9fba0412256c1df1041122608f8253228911e6338936a87670ecc54a445d82921c4409842e1894e44ca148c6d3061e4b343e18291040e1172148c2e1052111de2dc85ad099a12c421b91dc88e703d43d04381870a0e040ab4179875a125c0bc812e88bf185c4768e1885ff3f7c17f400186420002058c7d10161065e3668196877713ac1dd40f789ba03da223c6c9108d005620c8014887b1c4448844398fae4362130d1c304c10cd63f0833486671f84199443780ce463a219c5cf0c0d005e2e7801682b3173c0ac40e78b9e1492015c0e7005510be2f7802a884717cc01544218bee00aa20ec5e10055053e0a7802a82a7054c01543f18bea00aa1f4c62700550f7e30f802a87bb186c01543db8bda00aa1ecc5e900550f5e290802a87ab189401543d18a4600aa1e7c51b0055038e33787e1003613ac80040018002038a1b4cbbd06d109661bf8258832f0e840cb43bb8ce60f7a1dcc72d12fd0ede9cb8130876b20e479443b39bae04aa1d7cd1902550eae62a811e80fb01f40904399a56204aa1c9d4dd01d10e3e3f08f80871b1b4ca124249873e33ca03ac24900e90dee418900c86cb0e84ac54363804a22821a9c06b23710d3e3f3812a869b0e8c4ce434b8ce6139a19ac66f24bd0cce33685688607116418143098cda0c22198c74f0261072615281c886331cf47d841558cd6055218bc7e108650c56644906e85db1994a2242e9917a0522171d37501d10b76493812085ab21240a642c18956150215cce7d02ad0ad62f2802a856719b41b142a987162a32005c00b1e850a6e005892e851b002c42c425380162d32126c00b0fbd090e00593a28367002c0d9423b8016263211cc00b1eed08ce00593b4845b002c5bb421d8016482a108c00b299d080600587aa83bf002ca2041d580160cd20e0c00b1b25068600592ea833b002c9884199801631b20cac00b26b506060058d9082e7002c96a416d80160eea0abc00b1559053600589f28297002c577414980162d0a0a2c00b076d04ee00583b88263002c5a3412b80162d2a093c00b160104960058b1e8243002c588411f80162b12088c00b1525043600587e28213002c36f410580162cf2074c00b1669039600586e0818f002c36e40bb84ce0eb402440b18baa176c0c580b0816f020c99640b580162d2c56e8b37281e2aba04fc1310d71026e2c1904c812b002c917950f15dd024e0058b1f15b634ec549405180162c7c5808ac5139a2cd2018c00b1afa31ec3f48b76804335c43f48991110a1bcc5548b3120ee2b0200ec28f0421005638280930e05004e347897080170084009800b012a04ea009c0210016014400e8333012a41cc9f38b05150a004c54f8789064a396c1c3836f11ba226c21e909f161600ac14d8b0f12522c34336809e8027005440480950042002c09586cf172e27749c5400b803a004c0058021106e026c43593168017008404a89dd0026002c018802101361b2c7518a85003a0ccc55b8fe711ae2a7c1c980b527b62c1205ad5cb0135004e04d8021012a03a404d8447003a4f14010809500260ddc90f4013803a004c5e98a968027008400e80b5002602d400e83330062282405b8ab9003a0ccc22780b8816b02d455e801d17a502de05a8511013502d604d84890041026e452809b016e02d458540b78b7e02d405b80151012008441b801d012a1e4c9c58c2b262d02de00e8333002a2adc1fc802108ca02545878947216e2c244bb8a9e816b16fc0108837003a0ccc04a8c3f1d0e3b541d780b70bf2151c26484791f49026e04d88370041026e0158021003a0ccc04d8ab9156e2afc1a980b50c1a171453e91d7089e34cc3fb409b802a00ac010801d066602547f3892b0136160c30680bb16163a1c41340bb8056026c00e8333002a3f9c49590ab00a1026e00e8333002a3f9c46b8021012a2c1474385c5150e200c227837d075e3e8a028caf300a22bd42dd8021003a0ccc04a801520e63f948d08ab51506113c1be831480a3008400e8333012a005441b8fe5027617144018a8323422ad422783771fce444a01cc34b1bd500b69bb8993202900a647c908508de31cc4f4814880430054404801d06661f940108ae1088600a40168ab700720a6c09390c50b7e3564410875d04d2232c3368050807305340158039002a202404a8685170a4e2a016c02900422b84154802d21b62a12016c015003a0ccc7f388f711ae0fcc221838f08da0e3c534810d12a100a600e8333002a00845708a9f00522adc1548fe711ee3a94587802d18ae2a12016c015004200741998ae1153e00a455b8fe711ee3a945878af308860fcc1c6846b05da) (ReplayFast.packedGroup 6 0xdd479a81b907d60174129830d040e0af4246828d050a547a246c37f06ea3cd455f87e7132e2e44216c34325910dd612681b907d60ddc06588ef04a50d0e1af881e85771c0c0d883cf00d906e6126837f04a601740dc875d068646fca2382dd1e66381c56382bb0a420b8a1a1c2dd019606e4126837f06861b348d3825306261d7402e837725a641d42fc857d02fa01b41568707021e039c3398b7e86870aec17181b905ba0dfc12994471e66381c2908ac68317062c35f800f0282174c415889086732e7caa042bb837209341bf82bb0da61b2479a42bb85ba06e41bf824d00ba0aec1318f348577017412681b90eba46fc12942638a1247720dcc2dd0196094c0df824d06fe0ddc8ee830d23ba2da440f8ab1087e1054246405d84a60934065805d1072151c2ad409b8136049207ec7e101fa00f42d8413989b21692097c313191220bc21640cba75a04e408f40b38c4213b49bb405d81660934129805d2b6a06e202ec263019602cc097811f0e1a09341298377025606840df82dd006e0174a86854b021e5344186854108ea208424185d324d5098e06580b3025e047c171824d04a60ddc09881bf03721b8cada812b0342048401b950d0e1a0a4c035830d057612342a0847509064e4493590131042269c89e8c730316407c2c882788197094c0978465049a08dc05982e3023e0494131831d02620534386812b14f212845b78c991c2e31ac89e86af0d6e1afc4608be101960ce40f481f1101a089c17f89a71c4e0d0c44885850b0e08ea1a1c7cd105603d41ba881b0b41032e0988c6b0d5e230435f812b024e053438680cb1e8e1a0c204840b19160bfc2d389750aea1e92065c12b024e1c3425f84bb0a5a1abc0a6856f081620344d3894f119a19fc1a18657029a1abc11d80cb0add14b6149950c89432684405437d863a09ce30685830dc604ac098881d209a397c3ae87690ece19542838a111c2e14b450641b983721d42138cc8b189224e2097c12f04c7093412981b99062151c707412f8fce0dfc5ae8ac681670b74797824d01660dfc0dc828d05ba4eb4131825306ee511c4a285c7037e2b1c21e8abf0d9219948ee830d05764e34a6d848d04521324651819f01aa04ba0dcca0505b902ce1318677049a094c1bb811f063a0df4088855f06261d0c3a987450e6204ac0dc8541051a0574088870d046e262423a848307f245dc93590131042269c0c5827104ea09cc40f8c73119a1abc3778877113a22440fa80b30941151e18682bb20f1098e2a3824d04a60ddc2b193ad288e06fc16e826320920a348ee830d0576353424645638a8e157e126825306ee047c1be8111037e157c3a6904904d24cc4035830d0a82207a2afc0670ab7477416e45578d9213b407e442d885a1b5a2a3c24d04a60ddc18986d30a8e047c1be83b50221151e126825306260ddc1da93ac8a8310fc227848d2436120a29fc3d70e0514f6332892c8a73027c4ea84ae8a5710548ee45258b823782291c7e10b8216c2290c71f20f50e5619b83950571147e85581248a0b0b046e344dd889621ca26dc6430f8513062788b7907861654105915a895f0f641ed806c838b20e40e244418d8a2782215c3d907b646ac18043c780860e1c122430190722edc3e5847506010f1629d926c83831b4c0e0433b8276124215bc11f107209341be86d3062604445db8475131108763698839062606dc65a8c68838748e42bf9094838313040ab40fb8b6e03ec2d6413986fa044207dc5c101d604441be836e81af048410e80fb0382035c33286c52ae6477206bc1c101f6035c10e870d02720c6c0d991d1080606042fc90f88273052408281c10e1a087406b80fb0bf604ac38d871d0296049c0a682b709060fcc19d86d3141608242888515009202540e180a30272085c133830f23b904e622086591c0a235c46d88e317220f1c1e286e904e61aac26d84d702710cee220810502ae0e04108822111ae2e54471931a856f04140a5840302ae0e0411081050292077c0058b94838711040e1822304ea020c1e2844511ca0ddc6bf8e048383052410e80d701f617ec095814b023e094c18e870d0892244c0f18f01095d03ee06b81490262077c49440d7843a035c22e89a50255035e21581c102921c3410e80d71b8e041432c812701f6486c0d982b707861a5c34c866b012e1b4c41693a70222055c944833b02490ade15b91dc81f7371c0a481050cb220e409380fb0222025c1a686c10d2e047c0ab824d03c6141409284dd1d9a2f02282c31d03c606fc4e891dd018a53d41a0843f11922dbc5c340fb9b8e04140a4810b01f604942ca8a35018a26ec6bc811f25120c741be8697071a078c0ab8341177e29d207dcdc7024e03ec0a441c18e1a087406b8dc7024e05242dc85c7024a044407dc0fb020a13741b88da302ae24ac0919219023d03ee2c1810e81af163410e870d0a0a132c07d8105099220e40a480d705ca055c53a895f11be48ac2c981c1023e093418e8b87087e124c24781bf02750b9641c86c10da60c4c78a80490f220b9413340d7899620e4346868901ae0c4c78a838d0f220b9c73740d78d121a340f181050996132441c814902ae088453a895f116a035c3e1879105ce124c24781bd037e360c09d40d785d60c4411f806d06ee035c12640fb8996132441c86650d8a27840db85fd23ba))))) (q (q (q (ReplayFast.packedGroup 6 0x431c8d087eb131e2dbc9e5863706d902be7ea85fb218e00643f5879315c20e1434d8991131e2dbc9e58df318e627a405787cf20a6159c45840af91c62c345668773064a1adc49b87f90ba602ba296c5650bf64e1c296456ba18e00622b4c19d21ce4e1c2fd934a8acf194c5844565a1ce067223ccb191bba2b521c0c3dd0b590a7e237829f08d90ade2cc838080eb107c1958e0f1faa47f403a82b701a611e22b1c1310abf04143b185028ab717ec090448da26a00a20cec5fb02423f8c224848d0bf6067440f86670e721d7438187050a7627d41558e0e833b207c7e2848d0bf606722a0c1610bb506763b18b0b0cda2c2457989d70ece0e145a78991132e263c4cd8cc716de215c29685970fc2150456683251942423426980d5000a46ec0ce45418ec62c2c336875d1b2e383a29fc36d126e270c72e823701c914b65828c671fa9148e41580d48027004c3bc419d929a0672283c82b212512362fd92d888ff2c345878ddb160911e69519523205510b60ef8c66819303240768114883b2c6c6f28afc87230c841c843e7863e217445788bb1b1e16a21e7c56501cd0ed669b80088703405c0a34361894617521afc7e126ee16c4275847929710cb633985190e05017602e81530efd0bbe36682290d790b8e72b8c6717ee2c6216fcf9f22321c220d4c57520590676235846d03520672140c7e1065909d65f9868280eb0a048d68075002d099613a826515c50b763e885da856f006c815815901122d8403a42758c1a510a132cb1b06c22c72126c3812872052a09cc615027108ce0c89142833b06ac1774189814a033a0bccfa1047504f6687812081f7006c1478e450516105c81940f9837a11fcab040cb87b212bc91c83110e6e3e3c24b40b99e8a489404140b38fb219d43398a3c815f09d41e5409f802a2daa03cc413037242cc23a801102a631c202ec14f051a391401540198032043c16e4019817201e42418253049a032c04f831306ee006408286cd13120ed423a4019817201e4241825300ba027c15b80b900320494306805080f302e400c80739bba049200cc24d04a6027c18980b9023e0c7402e80cb06ee08cc039812b04a20414477898907d610fc00c82e3015e4b4c2bf857d2436120c7f388d700f20a341ee84f101f612bc1ed94a680f3049c328811f09063f9c4ab8beb11ae10fc2cb831d029a042c0bc818911ca239c474894f112224c44d68d4901f201e43bb80b281f316242cb810b027a03e40bf861300220b7c38385070bb103e62ae86b7236221fc07c413d827e04f435f88110e56169a0c4c11f09063f9c4ab8beb11ae05340ce9351027e09bc05987070eee039c35b849910fe157407c91b082f3162c0a08cd0815f17044c488ef06261dfc3be8c630c46116c0c485af212a4a4c66e8a2b0f5a099200cc5c1131220e40df825106261b4c78a80af2aa20ed43bf8c63173e06242d78179003213c2146c3d10ce61c0a057c6d3015d08ce04f805d01960934129837704a208ca138c67111b109463668313131246fc1da878118c6188c29142338172002c11980b9013e094c126831306ee09444d7812a84c755dc51f42518172002c082809f04a6035c146811f00ba094415b80e884a319641388957085908b63ec867300560f9a04fc09f04a60934065941b09190896142937108ea1074a33418b9ca602cc32d878c8167394c35286a3044a246204fc0b9025604c408f831d029a0174065824d04a606fc116875d04d21d8c3b48767020a098c171871f013e0d7c12885970b8202cc1be8483089e4e4493588210316269a1bec5c121660ce2128c35f025619b4098871f0e060ddc0928fd106fa1b0c14183cf04a21c14241854104de404a1afc12b02621c7c33687e10e0a0494137835e813f04ac33681310e3e1c0c131870504de027c3f0812506bf0df4141835e813f19b4184809f0d7608a429044a18b820ce21afc483089e404a131c66d0d921c0c1af82630a750d7e336869085f344f440e884b103d08b605c812b024e04c4126823704a611942508573045a0b8c38f880b103e26a422a84571bbe01ec3ce88c705f20a4c8ee8120845b207405c81310a7e2da4241825300ba093411684e10ab508b605c812b0262032c1268377051a035c6df881f134e26a41af8d7d1bbe08b43ce86c90a5a0bac0fe453f817204ac5b484830196094c0df824d06ee13641468dbf103e26a46ef93cf05d60f642a044a18172047c09580cb04a604c41268377094107f60fe822904c914862e08b9f0a4114b6304860d024a1704290c5250fc21f72250cb690906053411b84651b3a035c38f80e909b244f440e86130c221282270c30d082a0a14a7644d9837e136423a84af082a534226cc3d7086e12ba250cd9d0e4e1c9403d86bf118e169c17c840b12a61e8a1a1d3bb0d510a0e859866d08321c0c1eb83d1079e11d4008921b003903563b484e0815f144428a80d5015d06e633687850a7d02e61bb8253049a032c0dc83eb05ba06fc1bf834305062ac405c8375a9a2477205cc43f08ea00dc05c428385ba0dd4126837f089e0d0c0dc83eb00ba032c129881f1b823ccc3048283017302e455c42838b8e1f8401b93770b620ce427594b9060e0a0c8ee448d906241e41868e0e86870dfc55f8375288e3cd424682e30fce265c5c88343195512362ad824d06fe) (q (ReplayFast.packedGroup 6 0x2c0c38b85370a6a0b4c5a288b117ce2c8482e8a950fc200dc1be411d80a6324464588f30bba16a432988c71d7a2c0c85180430722219c08e887481e3014c5638abd1b6203c4141944f00a62acc5618abd138e2b1c3f48991131e4fec62490af103e31cc15d40f1958603c411b8abd025a06f4029944f1566271c563869b0fd226444c78c4916de42bc7278ccd103e01343f085b90c1222a42d880eb08620dbc16881cd044d06f620b82be825f06f4097441780a603c43668ac7081b1c34253877b237d03c60298abd158e36c40298abd0fd2263c4c88c49138e2b1c56180f1081a2acca2790af103e31cc9fd82bb9b3e1d740968b6f0d361c3425387150e5219b42b7896b0ef2414c8d084230575103607882838fd2263c14182bf80a6367c563428380a62b0c5b78abd158e1a6c38684a70e2a1dec1418ab123420926227908d0a5903c60298abd0fd226446248c8b138e2b1c34d812d04922acc727944f01e242bc4f487e1006e31cc9fd84a1156a0afc45886af0ca635242b7424980a62b1c6cf8053157a2a5c3f48ac7025a129c38a872b0e52347c029870d08ca2664640898f138e2b1c34d8ab505a62ae43f08037081a0ff40b28167156209241be8a7c881b10343598043082d12f61698065219110a61858010882f266464085a70b52225443d919d1ccd0b4e64c858318ce432484b88b705a6004a1f8d135111208f2096c12d024108f635f80d5047a3fc21bfd13d2b3504b65848ab7025a2c3c1bf80531b622c4a1bdc1e904750dae1f087d70b0216c2197c40903e233f2161d15712a901760a7824f00b909467a78820825b04b4090413d80a604ac302814a825b014c5898ab700322c244eb813d0fd626444cb898f18f631246488fe718b22dbc80e8acd05862a7ca269083224250ec2b78251160a1704025923522ae33146e98ae10d5e03141f58839037e153409692b324e909460298ab7162600643f58c7b13223f9c56682c3131e32644cb8c590216094457942c380a62c4c02f82b9a46a2b82128c05316262adc624901d1922275c54f944d21064484a1d80010ade243445b897a83db48d4571416987ba16c209ec12100a6006455b89d716122a14589831d15e61fac4c88c7b191631246488fe7246a40742438acd15c2017c54f944d210655e492390a3065d04be20b85a0815f16a4851878c80eb40bc2574053815e26942fd812100a6431c03a408594fe13d456740538bf6166c0578f91024204bc0298a9f010a2c2204ec475002206dc2484085a1ce2c348d080af010a06fc00c8053156e0274566411d83de194c6458c9103da1a046f78341097e0fdc4de94aa813b07bc3f48b591322263c0308c9116de17041a08a6900964502042cb0d0f262a1402982b90fd226446458c91004e2adc3f48991191607b44cb8c591922194c057846503de02743408af31a5a12fc042409d8fd2264464581ed132e31646488653015e119440481ef0d022bcc33f92471c9a12fc25d82c305fa219c1c888c4810b177402188c71d79014e2b6859921ce166409e90c70032014c2ad8085159e1fb44c78b6f14d202bc6878e5a810b3f5430685830a0e16640578053027a0c4c41791a102d21b3404e8df1010a134c10b86bd21d61d741b581b7104a437c21f857f1812124a04ed1a10032027497f8ad2813b0474329809d1515047604e8a8e810b468400c8583010a24dc08e934482d335c4a808826823b235c757409d889e05a2042c60d0239014e2cc80530ada0212029c0af105e10a404e8052810b02bc2cc813d1a1e021209ec0af037e0eb41bd4085810a16640578507027a3f5400c87ed1322263c6458b6f182e006402f8b0d0f122c2c5428acd23423b1c1b68c9d041904f609e80ae825f02bc41784bd0e960fc2042c5fb0b3204bc05786cd0032167c3f0812113ae2adc02f8b09161a2a143c4831d159a194c3f68991131e322c6488b6f0f1634b47e48a691d5e03ac10b808503c620ec33f88250e1a182486f863d0b6104be057812f075a09422d0c4750925167e057882f0ef61ccc70e459d8b1e04122cdc0750241166603a855a8b1f3ad424140c181820ad2197c219065d1636333822507ae10da2c3c6b710ba21ca2c2c1e91b2915ee51089008af33ad4154417b8fc219b40bd85718fb600b6275802c85733e5415c43c196822cec1258aaa859f319416787b680eb02bc4d2850700e90246757800914d203b404842978ec244a469c860f1252355c5d79449038e0b2c14b83c10aa901d62fd8b090bf63f1403a80190fd626446458571015e2c3455b805f255101d62fd80751f8a15c678e8b0c8a0f3e4405740f58fd6263c6298b6f211a113c6e08b6914d2003c06a80f50b36141a20fc0f5213d01d630080af1f2220c403a841e8adb2694057416982d2358a13dd0f10de50746111827b03a115ae0f883ff1b35137e5858a9f258e137c62f4569889226444c789370ca215922b3d08d001d0ec61d887ea83db194c38c81ed0cfd009e0138023004a442c4e342d585aa271a20fc41f10310fd6142847c833b0c7c1f683f51a4d02be2ad85fb15c206747ea80af218e006437187930bf6439c9c391a10ace00645e4456796de15949e58c7313d244dcac7836d0d6e088c350869d0ff20da22b2cb6f13d214b682988b0815f15a42b293870a5a06743f080af0ad6) (ReplayFast.packedGroup 6 0x1fa44c88c8b182e265c5c881bd0ca2272410f80c7042a086a10fcc49203a05fc71e8954843720e43bf87c10f8615f421441bd88ca1e4c3f489911916305c4cb8c59154e07bca1d810f037a367a089c053004202a4013812d235e271c55f8a970fd226444cb8c8b27b22e447aa901b02262ac410d8ab9043e2acc08782bf86f215bc123c4071a3d087e09685b9132e2e440138abf29ce20e406383ab27d2134c3ae8cef2436057c23485ac84371fa454b89c701ee2ad2089c027157e1fa44c78a9716de1972067d40300d9008605480270042129c6b887e920ee26449b78aa88043129c0138abf15822a5c8d387e917ea20740108991043e086c6458c49110a465c4d9880d174e207c1df85548153014c0138b3f0ca22abc09687e9073226444cb899b1916324462c8b9110ae0b440548ef718bd02a602986e3167e2abc7b48be90a6e19444e4901b158e1e4c0548af1019e27a408740cf8d1e25a439783ff05e2456485680cf0226091a054c053158e2abc59f8f6917d214dc3718793057e27dc23280a8857f014c4fb82bf1dd623ca168c053167e194497d8d80859b0c7c60d42bf87ee3bf213bc053160506760298af115ba4de40ce4027825a009c087419b85f21e8a013c19b004e36c4013819b04ea03c43f4899118923eb471e898f16de48844f1856f1ef644f484686ae84eb1c946cf419b80a61fa44c78b6f01e204b40cd8af100c62c844ae87e10892333461786d88337014c01387930fd22c0c14b8277166e263c64c899101e204b413a8b2112ba1f8401b82bb15ba0a2c12d87870d62066a12dc053025a096cad0817b0a960d7c317854700d9096e336825a85171f846f08309051e2e7c00885b102020a2c94d42bb96de113c52c882084eb014c4fb860d1f1209d214bc053166e26444428c8b168a183c6ab85d1052d09de0298b03166e009c3c987e9131e32644cb8c591322322c63d80f1025a03945578f69261e37448518b4504ee289c578810b05070bdc89a8449005109de029866d13ee09d4590895d006e37842d58475051e374c1f583e307c2392c0a8828924a109d62c190c918ce405c119909f08e6035212fc5b904bd09060298dcb26c9028622480a081530c744334027825a009c08740a3821e04b2013c0a9004e028c0298b3725d22ccc096822f0b72097c253864a845f2c5c306943e814702a40138b3300a62cdc0518240804f009c3f540918ca620e41898ba70dea1d74137854520fe486c12b4027812202a40788991131e31ec013822f246a2bb2117cc49025a08bc2dc825f094e2d949b78aea84bf1b346f087e10ef63bb4184827124a22e7c08085b0845f1a6c9b781ed823a0b4c0f6411da46a2b7a013c09101e202a44c88c49203a38f44c78b6f1fce3244645812d004e4dbc08e8ad9168209648ab822f006e16e440587e10e1a1ca485985a700222e7c35f85ad0b6218442759567020108be34d81ad963a0b4c57f411d8146202a05acc990b0618348648bdf212e267c00940a38d9a1032048c0a901e204b40d680910fd2014c5788b491322263c4cc8b6f1902018c59080530fc227a46488c8b0d9a16e46f08ccd0c12184407e85b1152a03ac63e811d04b21afc1dc83230b1655e480280a3126e078c1f682292712097c56e406380a6018a048c7e9015203c40d6812d00a6263c5b7825922ae26444428c8b063a2d244fb82370d3602d48ee82930e6e4e245a2867f126e3b1c0f4858310ba024445d86b704ee143437a41ad815203c409681ad00a62bc45a486cd0d361fa44c88997133232446638c8113d215ac0f58b2112ba1f845818ccd0c1216b407e85b109a62a540758c7d045e14dc29a84fa83d7263c2c1860d177621820d6c05316921c3405ac05306261b3441c91bf0f961d743c0865f252902a607880a9016a0902067c05703d60bc44f2834508e20c8c0d691e9019d09060298d9f166d08fe64c8583097a08cc63340b5825a014c59b84a70cda2ccc3bd8aa51fd60d6456940a98152367c05a422793d2089a0afc83928b22e7a05ac053015203c45578f6907321fa413a87cd0f9e194c32b865513220904375823f016a15a457840b58fd22644471846502be02d211fc053097e2c0a0afc12d023b0a4c8ee40b580a6059c4fb85dd0ade22fc478873f081e029c22783cb103e0b3413c40a981e20474054869b0fd2264463d8c8b1922009c91a87e9131e2dbc54d8259037902a6029811d01e227dc5578f6915e21fa405a899113360ef46458c91126a215c0af80a900a62bc46e5912682bf016429b85310d02442c3e686570caa401c2ed888d014e1e32054c0530fd227a44cd8857132224d46488c8b13ee08bc20090d71ada0cf434080a902be058c3e8832105ba11b42eb849d0896184427f422f80a627a44fb88f30ade089e03290d50a51047638680f10d3604b423287e91322263c6458c4919222dbc013811d094e1c5439587291fce38f412c866d0b4e06f45558a990ef6455c8598419002a22c435f822f087e1534008869b153a0b4c5508335173e06dc0e6c101034906f639587e91322312471e87290bba231c17e85a90b4e1c544c78b6f132e31640f7823f22ae086435f885d0c22218208ec0530fd226446458c91004e3da402987e9132232446628dd302ce0a9c4c78b6f22ae0964557899718b21194386869b023a))) (q (q (ReplayFast.packedGroup 6 0x11d405187e1023e0534074812b26de235c19785b902260444093831d1e46423422a806f0816033450e406f8d9a056c0378965012108f63f0812d0b72008408f812b060245da0cac11f029a04ac0a4936f12ae035c082810f00163f7469589c917f6406c6e1861310821adc45c831d089e394c164885d04f5000609685b90042047c074812b029a000419781950262068408783c9077a096c0ab81ef19fa0c7489e840b1016269c4d489a1129e23346bf8ddf11fe19fc77d8341211a1f3411e888b0b4e14bc803425b825a00dc2dc833305162e7c9bb86b104b50f263f08131023e04ac241939106030aec4d04195800204b4010811f01d2043c0ca848306020dee336877b06b10c06074812b020a194418e82a1101641344d3858b0b12253c6bf8d7d0cfe42344e4837a832b1b8c095814d07f2065467e810503de097c0ab41958ca23f9c1fc917712ae33f44d089c9203607c40f488e1079100060968021023e03a4095871f0262000412f866d0ef6055c0ca819d86b2120a0cac1ef196500060968021025603a438f8131021e1ca4395870d0dc6047c0a681050ca2065418e82a1033a269c4668d7f1afa22444e4858b0b124234357823b0ade07a48528000833b0ef408286e301d204ac0a68e3d101e0fac0ce8111022647740638311060106762b782a1063a1944238819d11ae255c22c4195823e04ac0a68483032a0c7c65989a7134207a444888e10b120f9a238c7d310e2237c5c884599f92272435743c9863e413442e879f07910cce115878708b20a2483e427380ca256c357406f929e352433f867d0b5207a425d885d0722224200ec66d0fc201bc3618333066a494423a801c80a7014c13943b380a60eca219c05308650a6e029829a88db014c4ae446980a63bda22fc05312850ebe02983ae889b014c961444b80a6372a21ac0530e8110c6029912a82eb014c0ba442980a64e2203ec05300f9105e029896c881f014c91d440d80a64aaa200c05323dd0ffe029938a87f7014ca6f43f780a61732100c05304010fb602992fa869f014c1a741a180a606821f1c05326310f5602992dc8333014c0cc43bf80a641721d5c05326f10ea6029930e8733014c821437f80a627da1b7c053168904ae029812a868f014c578434580a62a5219ec05316250b460298b3e8587014c59041d180a610d20e4c0530eb1029e0298b3680771cac3c7402180422af4013803b025a014c5978b332a262fdc59b87e9103a06444c88c491f5a043c13a8e3d24420dfa01dc05300422cdc55e803b003e2b9a01dc05300422cdc0d780530146008459b8027165e2af44f1812d0fd226444cb898f18f631246488fe717222dbc71e8ad31ffa2be40e886131ef60a8410986bf0d6e227c10f858b126e12a4acd803b1016029c05683410d3e47dc0e4421f8aba062c40d836c83a30adc40e88210eba10fc91581679072059a0cec31d0ca216a42ee885d117e07a40e84115a2ae3b42058c05326f23f740ce404580ba0f8ca54847507aa0f5c15a402180a6009c0228021235e087c3f482d1132100860228027025a008405887e91322322c60b8115021d0a7e3f489971722406c4c893d90ca2322c624815f1336215c0a38187089a4fec1d4829e828f091c4a441158fd2263c4cb8b910ca2272480d899127b2322c624815f16de0afc1618ab2816300840228c0b004e2afc7318ae88043051c0588021008a009c09687e91322322c60b810f0ca21fa44c88c8b1892057c4c78997172227245b78115058738f41614167a5a628fc2bf8289243630f208ac2fd0fd2263c3288997172227244cc8c811932264455a8ab12156044c55c8a7d022a0c244aa415f8e562034151867e822b0adc2dc8d1f07d6059c0b2815f022a03ac2d885af0faa445c9b891dc8613184c22b882085fb1fa44cb8b9113220bc417cc3fd1a3d0bc662483fb0ca227244aa82dd889e429a0a3c12d0fd226440878045004e2afc0588021025a3f9c56a8113151a312471e901d1922279c37187930fd2263c57d82d3163216e40a3880b0e5219e42b7957910dd051e64589e71a92051c2d442b78bfa093a0a3c9e7063a24dc2c2885c822720e429586c0816306bc022c053004e2b1c010812d00a62cfc32887e9132e2e4480d8113139226444fb80450b2e02c45a48ef717ee20740c881470d6d02c60298b03021e014c3c986e3167e19443f4898f132e2e444e4901b16de26446488c8b01622ee434090a30a6e455c02989f70d1e1adc4b4839105b902c602987930dc624d46458b3f0ca227dc0f491570d0e1adc15b888f10ba016425f89371d1202c4298867c856f014c0f881e919162cfc32889f70d1e1adc4b4885d0e5e24dc4148390808b014c59f86510fd2265c5c8901b132227dc590804516923bdc6588bf7103a064415b404580a62c8459f86510fd2263c4cb8b911392406c66382370f263a045818caf08be06f402242dda41e1cba0decc9916de525472a411380a62cfc3f48997172227244c889f725f63eec40e881f03221adc089814790e60c7472983468227394c0a340a9818e086a010c0270152008408987e9132206f410f82d1931e2dbc4cb8b911916312480e8c171c7a0b4210fcdb1167506f601387e9132231246458c17131e2dbc4cb8b91025a06f410f8c49203a3764168d1571291087e6898ae8837b) (ReplayFast.packedGroup 6 0xb1a028c0b103de080458587eb132e3164000805f107205e4097873100a20bac5798a9f28fe0f1c542412f8efe20e40088475061604bc3a98166840320e40df85c91b524aca0f7c839000216e429581d10bfa47743a9831103ca0fc432292d30eba207c21f83b883cb20e40df90752566124c0088b9f1875074641c86d302b505e602f83008163054c3c981790256047c0828483063e3f9c1fc88d711ee02c40a58d590886244c3bb846b13b20de4460821105f502c60bc8483023e02c4000812b1fce235c18f81211072041404485f90bfa4774753831103ca055a0bcc179016205fc0a981d103de0dfc8ea82d1068e0eac18f87e91322324447182131a4e0b3420784511ffa071c0a084fe83df07440bc823d055d07460bc91951562007c564417982f22ac455b8abf00021fa44c78b6f0bf24d342fe86670cba0e3454b41798162054c000817903a23fbc19e41d1907202240458fef05a209dc1e282c308da188c2fc85fd23ba1d4c18881e51f2e074412583eb06de33c433385af222e13c4a9a83c283cb1d4c369838d0cce1e420e8cf9703ca19741a288df133634720bccacd232a2b5441c808b00020c143f486230b72264462485fd23ba203c3a9831107d60f9c67884c10b5d02c600080b10256047c241831f1fce0fe447b817903a2052c2218d590242244c235800b03c60bac39891dd057a09bc53041798242054c08f812702563f9c49581050a3e20e40008153023e049c0958fe712ae0fe418f810502b61b4c0ab81e90292035c00586590ede262c5fd89611022135c41289a708a622442c5817883d317f43a991dd1072199c3bf85b50afa004413f87048163054c0008201016247520f2c31f06fe042c32e88d71922238c1098def067e386c0f28141094a18a20adc5b923ba0c442fe875303d21f2c3e18bb70f220ed43228f0b05ce012424a94f504ce04ea058c2d1232a1fa44c88c9111c611447fe815b068e02c44f4859082b70b4413b87e9131e326485582c31322056c16887e9131e2dbc4cb8b91232a17f48ee875307be0fac0f7883903d20a441f143df8b720b443f4898f16de2644648831f173237bc06281e303de10aa100c001047a271c55f8ab11b3e1fa48a583df0e1a263c5598ac116de20e43bf8f1504010ed68ee806f259a14443e58bb7297218b45bc85ae847b0ed47f7823c885720e42fe91dd176616543a983110faa1f2c5db862d16f216b211ec83900022b5456685f90bfa47743f48d1f0ea60c441f583e7047a199c7c7838d07e304ec24b423d852208f21f3c839037e41e42498a99087e46849ab43df8fd2367c68f899707fa2e4422887b087930b441618277078b3614855430595aa2b3c3b28aca855f452c55941ef8da607ba055c1250156052a0a9c15304b7043c090415380020abc362866504b6043c18283df02a60ad41ed83c4860b1b143c083c900220f6c2578753060a1f0c32187c487931b14332857d13e212ba1dcc13b091d0ed63f5899118924f7a1b5c36b0fd50e960878ab686f7043c19e436b931e2dbc9ed42af821e0abc090432f863a146a157c10f055e2ada191c2d1003e2ba2157c2af021e0c8619e82c5803e2b82157c10f1616000415782c9058a043c180ca9f07622c32164c73107b2163425742c7868a34744cb8b9107c50b160e286d324360f6c3a9842a855f043c12d812084f72da4846848b001d096e08781f1156d095e5649151153108f64c889971fce2e4488142018cba2a5a0f8c7e902b626420f7c65d1f2d07a6398821a80cb38f40e4825922ae01947dc86ae83931ff4405419d8cc211ca0cac44b0401056e19e8fe7159904f611083a4825b043404b411385a20d1c073cd2f06dd0336211806c814b10c406140978da61cc44838511051d01de3698753071a145403b408d884610bc036406f8b7a025c51a95908003008408f80e9025600040a581d500de04c438f8b67065e269c4d489ad129e23346bf8ddf10ae0fc40ef8489014a49940b183b880df0004010812b03aa052c08f80e9029a04b43c9806f0906023434d81df027a0c741d28951246a244c4a78d7f03d202941bd80d7029208e433e936f2a5223dc24f83b48157482408840a3836213e2048c67301cd02360108105025603a408f800103aa1e4c096814b025605340ef813d063a0a841d28951090a244c11180ab03e2043c2c4885d0e7e231417d890311ee31244068e3d0e5215ba037c31f1fce110c47b88211206207c489888912fa0b1c0f781f11281014e15784152a1218c41b54051811a1df451f4001804204b4000812500a2052402981311bb6043a029c021023e0534074812b02924dbc46b80d7065e08e4051860d0b0643243ae800b1b82120c029815703de4dec67e8f211296102c190832311fe12042ea40539072008408f812d02260c4c3668e1d022215140e4897324360abc21f907f04ad01460108001024a047c09680510342043c09580e902621c7c336831d00a501460108125025a0144336877b014618346e0819c80a30084082812501461834010805080031194010811f01d204ac0a6800101ae0524197936f12ea01bc09882691aae24a43ce8ff10aa20644162884b0d5e049c460871305fe169c0f7840b19f901be0968021023e03a4095814901ae0cbc11c819500de43340ab406f825a00dc010823d0906)) (q (ReplayFast.packedGroup 6 0x884440821322be03bc0768ffd0542219435b88b30f9a24243db93ae823b014407b811d161e014458e8b3b15860e543f4898f1932264455589ef021e182c2c1831d26ae24dc11987b4823b014459d8ac301ee0e543f4899717222aac010811d063a08849ab843f161e17048ee852b26d2034603382850e7a50d406840f78032014456187eb13223f9c56c80f700bd04ee27a810e81ef014407b8a9115861fac4c88fe7133232044c78b6f132e2e4449a8c91189227bc59d8465063a0a848ab8aff090e04ec0878ffd04261a1c35b86bf111e225c2d381830192367c10f81430a62176207bc05115861fac4c88fe715b203dc02f4145875a136207bc05115861fac4c88fe715b2263c5b78c91167638fc0288ac322ae0a841d681bf021608dc0878ffd23ba14ac03d868729a2228c43e843f01ed04f630b8ed68277102440682a5107d04b60848e72823b2b647f58aaa8203169c47d819a81ef014418e8019004219dc0c4836d076e3314111840903e903661df80b1889a0b42055c051157e2b0c75a8ab080a3006402840a585e201be1fe880e80c72ce44f58b1b15fa2aa407b87ec80c3018c161405b960a379c570405180de016c028869b02a61e4c0908061160a1fac16a860d1322263c49a8c9917be02d484b899f213e39fc1b0819d0d7d02761d5807798ce0b0a037c05b0002014436286650d36054c3c98ff700de027403b8145014a02ac0ae8753176601b41fb80b10a220aac044828f08c102c63c08ff70d8a19943a98bb300da144496682b113e20a3c665857d247a214a052c04b014902ae058812b0156047a058c2d525b626444c78c7b18922dbc7278241023a07b40e48227047e2b8a052c0a51fee1b1433287810b8e44340dd8753176601b415884db13e10276037938700b6054c410860d024a0b0c5678fef157101be02880011fee20e404e81b7016201bc10e845b02e101be000815300a2016c037875d017d033e3a980ce817f432478340b190723fdc33280a50d8205f41c640a58b8e1b140258f2f23ba144496688ce813b000404e805080ef00040288ff70cca01da04ec78100df20e436291dd1e5e500a02dc00100a201bc090800100a2016c03787eb18f60cf415c8ab6812f1b1428287c480df1b143f086650b72378403786230b62040440a86c50cca3ab2037c1850d8a1f8429e89790f0216e46f08665017e47742d8862d13e1016e000805100b604840a980510002016c55b800100de022402d88390d8a14f404b8475043a059c09d809d07d6347c19e40978002016c0f8406f80b620e4362853d0fc219940088dab12f2573487182c11d81016e41c86c50a7a1f84332805b0f02004435d8f2f05ad016e2dc88390fc21b1433281b70c4616c48ee8ead033e53d2028c15300020144095811f00b6052c0ea806f0cce0414090812b027a055c2fc80778bfa0e32037c105029a04ac0a480d7001619645b289a912c628040f086f113d2370c7ee82cb0a1e1adc1c8896080b70144090815300a201bc0588001024e0414092805b0222160c096837102ad016e097805a80df0144090800102a602c441c8051020a047c0a6812b0b7204bc29581790292035c00585fd23ba056c3a9831100de255c0e0406f852619646248c91110a204450086f1081609bc285850f057a16a41c881e30d1a3b341a0405182a6014403783c900ee07a455f40779a422ba457183c515bd01be0378ab700de0144190406f80a202c4000806f157e513c7ee881f15821d74333835880df014419180770b7201440a9879300de06540a287e918f63ff491a87e9131e2dbc4cb8c59009605fc56f8a9b1102088415088b322be0f1c0759249150101be03b817f00a202c40a9800100de025c1a3827708960d1468e8991132e263c4108b9116de184489b81a50d6d01de02880b100ee2adc000817901b101de028832300ee01440588001032a0b148ee80a5003e07be54d83b115d50296333877f036101de028832300a202c40a9800100ee0d1c13b87e91322265c4c78b9116de3ff489b89e90d6e02941a281a5868e27a47fe837f089634c4410831d01da084c10f40a580de0cf203bc29b00ee025e00f80010da6273c5408adf1a3a0c744c88997131e26646ec821317222dbc6408ffd0542455c35b8687112e060c064818b0aba087c3ae915f06da430c1c180eb087e199c3988097002a14443eb80a480ef0004162806f8b821b4c03785f90bfa132403b40518162054c0288abf034a07a655c83c5156906960d2812f156d06960f78ab680a302c40a98051034a1fac4c78c99025e07965858b0503a342ac57941a580a202c40d28b0b0fd6017c16a8b0515e603dc54f41a582a601441e480b1000204b4000805b0f261fac4c88997131e26646248b911932320471e89bf02f2069458c8afb1672071611f81c8834b247453a8b1b0c1a10720bcc6670efe0d62096c1c5025a486c2fe81c50ea601b410382e480b720e42e381bf0bf2486c8ee92b30e8e0c44131801080a302c40a9805108b604bc0b3833d0002087433b87930fd626444cb89991892331c6408e3d137e2c2c18086e315e62a7c5428d1f1b3e102402d85370a6a3c0a0b8d21b0675059e31181b701fe42540d2857f02e210ca097c1b7107217e49158c6880a302c40008051067a165c23681d10a5607a48ee831103ca) (ReplayFast.packedGroup 6 0x4563f08333173e11dc09040f78fc21b243ae8269062e0acc13891c309da49445cf8475036e05440e640d180b2000401280510046047c0b9848300e604ac7f388d70d9219943f08b6918423aba02cc02304b500960118025024100c633384af00d610dc39e83d7044900960128023024a014409881052072043a012c051004604c4082805902ae06842dc80250a561d8c09591dd0442207c21f80d1029200c44694059804a008c02881a1026204143b1811f029a04ac093831d021e016422e81490cb224ec6df881d103e41344d3861308aa162c6be818b0d6d01668ee873d09c1009e2958d2302a5009601180510b3a04c200ec01d0512046a011c01900460cf402880231f8e03dc7cb87e9131e00941618c6b23aa2dbc8ab913d0d7e246c43c86b71932264449a8c9106fe09dc087860d09ea376c20f8f8906ce1e3402c8f5e804b008c19e805100463f1c07b8f970fd2263c89e91d516de455c18e8597132e331c4c883a9004a009c33b869b0b7209dc087801724420d1435f86b7008639a44848edb0aea05ec1b78ec709ca130c28040f7804a009c01180f7067a008c161802500a23f1c0878ddb01120dba07bc023067a008c01280270fd2263c3f086c90cca16e46f082bb26d64652011c019004501963f589991902265c62c89911892050c02180651a6a203a033cc9901910196635804304ea01942d3899718b2035435f82cf103d01963f589991902185c128402380ce11940118065138e2ae42c1860d0fd231ec2674065804602f4011802500ce014434d89ef163a1fa44c8898f18922dbc0324023874a019c08e87e91322263c6248c9116de3eb40119157227a043c5828c6b0d7e376409640c9963a13d45484089a3ba1cf4284406580ca02d2033c01900ce022406480f7138e29f40ac8a970fd226444cb899918923164640913d156a010c0a18115028a02aa0acc9c7004a009c3f5899110c63124558805f004a1b2402885b9006e0a2c9a740f781ee032608780c9156d051669a8d1e82871c9c179880d0546393208ac18722b90326044810f00ce1fac4c88c491f5a263c5b782d50192455c89e8e3f150a2a7c5798043022a04b613a85a6822b1fac4cb8cc701aa1afc7c1881c81931fac4c88fe700be2b32044c067004a022408a89c70fd2218c55880c9156d045604480f7817a019a064c037002e11d407b40bd8fd226444c78c4919222dbc7d68e3d004644f48ab80aa8113014401280270fc217041c084eb02d252e427683390112043c08a931681130eb4364830703f9019e01287e100a22b0c4f7811d00ce2c3c2dc80c915b21fac4c8898f18922dbc032817b1681019e028811d004a04b49e28b0f002f17040df87e1006e4774295804b08ea0ce4033827d01120f9400b8159017a13da096c5c100a22b0c01280270fc20eb42ab8b0f0b8206fc8ee80c906720c0c56c411d80a2043c587411587ba17041af40c9863a3f9c2278f228157488413a8176804b014401282d123aa02ac1a283970fd22664640898f16de265c5c8899119220dfc2328469103a207c0c8831d04b2394c19e810f1ffa084c35f86af0f42224c064900502ca4672055c051004a475405583950fd2263c5b7899717223e5c168837f08d220743048115008e0b0a08ac5c104420d0c8af40ab804a01440558fc705a22fdc21f833d01ef14ac0a940ab804a014406c4025803203dc2328051004a271c55f87e91e6a10f45fb8991132e207462489351bbe2e440c880ab04ea48841508e530d7e1adc42e891b2272001c2d38d810cb6347c2898540800f1fa415086af1242230435f891b0d6e265c5c88e5310ba09d46ef8991126a10f40a182ff0f46347c2bb81610316176c003851281570e94012c02501ee045408e8025163202ac01080f700a204346ec8145154e220489e8c6b1c2e3b440ad8b0b025a4d9a0a2c0f7004200946ec811d163202ac0288145103a185c30a913d02b63b4439384090c95056e39281a915f5051618e8b1926ce05145468d1d131e2dbc0de8b8909a610fc0ad8b0b051e0f4474e415b8eba4d9c3338e2302030a142574025823a03dc0ad81008047008c0128cc482b71fa44c88c491c7a09d47d6876317ee40e4910881d0322276c2e14101820203dc3f48991192204743b1831d17b6043c54f80471609040607b82370fd226446248fad132e377c64884650ec60c741508e3f17b609d4080411d81ee04740ad81158fd209d49108dd91322263c6248b6f1f5a44f408a415b823a03dc3f48991189238f47d68c9104ea1d8c910881d0c260c741508bdb02ed054e0df83ad06e9047608e810f1615047607b811d0fd2265c5c885970ec62fdc40e810f032251fc2ac845510e50476055810f00bd02ae05580f702a604743f4899119223f9c5ee8ad515322b3c3b1804682a703dc08e87e91322263c6248c911fce2dbc7d68bdd15aa2a640a98e3d04ea169c8d0822126ae457c0c68ffd05b5054e3f489911fce2b5454c89971722165c3b18bf7103a0644110913d0a65047607b8237023a11943f482751bb226444cb8c491922377c7d68bdd02871d8c89e8100823b3fbc56a40f780a22cec56180f7072a1fa4555898f16de04745488143065e2c720a1c051161e165c028811d15222cec56180f7072a1fa44c78b6f132e2e4462c8aab132227bc232810f063a)))) (q (q (q (ReplayFast.packedGroup 6 0x3044f38ad51676218c3f440c18182009600980250196452c06589830002272c0658013270e02fc00284fd04ae2a64565898f26ae1eec2f887cf0fa20c9c19483690eee27a448c40cb8002004c9c3800515920c949ab8a9b09fa4c1205fc0bf00264e1ca5e80cb23e62b52065c0bf0183004c9c394bd17ee452c56c40bf821e2c2c05f80c1021a004c00295d900021cc4333828d040903062cb80c100264e1c00286670e62165c9e58df318e61d743bb87050e0621cc1eb817f002209fc25740bf821e004c05f876b219d030600987e9132e2e449e080bf0cb234ac7ee89c9039d02fe56b914b15d5004e00980d90002004c8ca82d1000a048c7b58f96817b00042fe80ca811700040df83a30b8204ca009c0bd002602fc045844f05c5022e1ec80c107b6022a060c0bd017e4fb2045c001000a01b41059239017e043c333904906323c149ce8609021214ec8ba93fd0116030205fc001002600140918103017e1fac4c78b6f01ed02fe002810d017e1d742fe80011072045426584c9019e3d14a18411580021d4c41c811504aa16548ee863d0b690456000875323a21a5a081c001000a048c3f4898f16de043c07b40a18002132c264868d0141004e05e80132a92000400987e9131e2dbc002812301ef2c2c3c494c88027000405e8005021e16e42fe91dd0416109407880010fd2263c0098999190203dc0848a13078226fc43140f780020e8440982ba81e300042fe91dd00d6082c3a983c31e8a4c4c2c989ba81a31d8c5c68bf6817b2b3400087e9132e2e444e58ad508ca00142fe91dd0526043c7fe80bd15b24e743b1843d0c26001c56b82370197042450940bd800201ac212820b02461d4c188910307864b9c050cf4501064c4a009c001074616f4637400f8ec644e2002c0050026003c04e837a801f004c0078ae722962b4a007c013001e009656a914b15d1003e00987e90ca2265c5c8901b1322322c624815f182e266c42b8005004a0bf4007813d05f22522007cae307e6110c444800e804b004c3f48651132e2e444c88c8b1892057c60b8005159e2b2470a81468027001400982d1232a029c1618651064a1fa44c8898f172624da009c001000a004c5978ad3162e0c94227935717ee2a94599831310720dac5459079247237741ec4013800a004c23c8013004a1fa44c88c8b182e0bf45664013804a2c2c01286510fd226444cb898f191631245c88c1702be27240098acc804b001408784790002001408787e91322263c6458c99182e0bf48d48acf069a18346db8a7e8027006409e806f12a90016012859700262cbc56989e30fd226444c78b6f000a0066227832516de09ea009c0131616004c2cb87e91322265c4c78c8b17222dbc60b901b00320bf40284099800220e425383a1019501463c483250acd006656680138032004c16891951f2e0efc8e5401380321fa44c88c8b182e263c5b78c490b2e004c0878099000a525a009c0190fd226446458c17131e2dbc2cb810f00a2218c16e8005154e4e6c359832516d23abc534861120a6004c10c80ed0d7e3b1c3d040518002043c2328997172231644c88c8b23522b5454c8ad300a21e4c1a6901b1ffa08847aa817f14fe22cc1e38aca813326446458c17132e2e4456a8a9915a62b249ec901b1eaa0afa028c997172217f48d48ad5153229d456b824f0151006600c802585a2029c328919506fe165c3f48991132e263c5c88b6f08a227241928dc11d5e423449b82230b0d008650c8000803f00042fc949e80331fa44c88c8b182e263c5b78c490032043c2cb8863000a2cbc00f8325089e0fcc69e8564800b0b7417e8ffd273e0c942278eaf000a084c106401f800216e457483a1057647743eb94d48033000411b91a915aa272c5698793053e2b243f48313132231248ee8d9f108a10943868f8f1add005e19b80018032008400b814b023e04ac00f869b000248d433b88cd01320282010c0190042014400b8ac3156647544e387e91336215c89a80bd152e0bdc0128ab91c2a31ac3438897156a513c03293fb296d009600b80211566014456180bd152e0bdc3f491351336215c8ea89c70b2e513c9fd82f518e620842378187004902f60108017017a393c1d240bd803e0084028801701e21b245618ab30fd244d44cd885723aa271c2cb87e1289e207c9fd82f518e620843ae91c304c209c4928817f004b02ac4394021804a0cf401280210586005c08183468043007c3f08025002e094c0288fc700421fa44c78b6f068e11248b8881f1252085c3ae836f066a49c426683a8804b009400b8253004219dc00f869b0fd226444cd8c9110ae0282058d1350155009600b8ae1002e094c05e401f80a2005c2b1801701a22b8400b82530162007c01240d1802e094c0588025003e005c12980b1004a02f60288aed017a043a058c01700a2016622580b0804b005c028957c802f006400b4023882a0f4a00bc023024201640118017024a432400080250046034433280510eba09a4013d1c123b9005e011802701a2016400080250242008c3f086650b72005c0a4811b0c1216b4275936a802f16e400b817a804f016400080250046009c09290c900a209a4044c0890241009e011812100460144012800101a204540a4811b0c1203dc3f085b9006e009c29585b108ea477480785610a11046e028802309cd) (ReplayFast.packedGroup 6 0x1460008003005e00149c380512872025404e86cd00ae0ddc03787e713223124060812d0cda1c34127880d01b60fac3bd94bb0a71015e0008a490b8e037c3eb8f450b2a12ac5e88ce280a3000ca1c80950d9a17046f9860901f900be000802f0006015c728834d037e20e4065837700de014202bc001000a000c1bb86cd062620e402b80490f7a1f243e5854b0115015e000883906261b344779521247100be000800306ee00bc728804b107206fc2e0805681970e247cb402f8002001400183770d9a0514189802f107201243de826d0f921f2c3bd8399062900be0018377005d00f63f080ff007a52e43c08ce280df001434d8793159a1f9c4c8898f1892275c0378b0515e607140a340bf9f2e0e7c1a2400580060014052d387014a000c1c28ae0814b000404e80952872292450580df0b8e3d148ee8595141e12e41f5919f103e0ba46a992b4813b0e141a34035868e0e6c7cb4005800600d4002807787160d12002c001000a00d60008003006a01dc04e8e51069a1f9c4c78c9903c9027600080771072000c1bb8e51037e014604c805120e9026618884ae80ef000401a8003024601dc04c82a9263e0c143f38991132e322c6248b91182e029204cc00100ee00d41a68989087e00ca045c0012472527c6b792cf05ce32f203bc001024601dc04c8003062600d441c837700921f9c3de8991132e322c6248b91101a0fac6b78055036e4b3c2318ca305ce481407c81e31ae201ee33f92c080ef0004001837711de0f6491c4035800220e40018377006a39442e081bf0096015e09980ff0b920c2c24b805183a6125201ac00306ee00bc00d801f87162a1200dc001005e0c4c010801f240a545400d85f91f5100be000898911de00bc0d18463247215fc6fe402f8002070c4774029871629fa00cc00107421342002c34d0679000e0179195000a00647e38051077e00d403b87e9002e31cc62982dd0d1e242c343889710fa207c3ae86bf0fc20c943328277132e263c4cc899b18f631646638b6f1902215c7578a691942085c26992711f2e012c10c8057068e0bdc0148ebb07de000a02bc01701d6165c34d846501160d140218edb0f32000c02b815c806b027416187ef1322263c4718b6f18d6314c09e89291d5e29a4343807b111e22fc01a409d80021f84332838f1e81014601780191f8e46541bf8005014e1fa44c8898f11c62dbc62983bf064a3b2c6e08b691d5e29a48468c730eba1a1c03d86b7111e22a445f803518ce0b0c3f0853f0ba621740e583ca806b0c9401a81cb04f20a6402b8f58803300bc19e802f232a00643f4898f000a043c04e87e10b720aea00cc02f067a00bc8ca80050fd2263c1df801918ce0b0c23687e105750066000802f0fd2263c8ca834d00320d12017c02f00a2032a017cd9f023a01440178711017d02ee00086c91baa082450984c901c203da017c11d005e01443f48991131e31245b793870286208440f8727227a184c3cb880f0176218c1f989ce81771fa44cd885700a2272c5649085015500be05d802f00a21fa44c88c491c1100be028802f270e03d4211904881ef3d144f640f58002001401780510cca0bb421781b902a613247a28185103e13bc3ae870503b61af43468181055a100205dc005005e1b140678ff7019900fe0009049084e1994364803f0d29014608a80bb0fd203dc3f489911892202c05d811500a203d49864051822a1b8c0b389d701761fa44c78b6f028626446248851022a1fa44c78b6f00a105a600087e1071e17041c0405198a61e2402890870799059e5668115805e056400280bb0fda266464089bf131e3264087811502cb00042dc86f682bb060c733415b80024cec8ee415980020e8c2e38c6e80330dac00c415380024cec06640bb9b3e0004002802f02a61fa4362811d1e961e4c34d870d088205fc05d81eb160902ee00081450d8a19941c780ba82a7001401781518d8a033c257414580021b1433282ed0d2a08241a48ffb0ea50476002802f02071b1406791dc81eb38dc5b440c1894e021662480c0805f06bc04280f50fd200bc4c840f5810a03d408187930dc64e1c5e480050d362dbc633811d159d040e04287e9132231249ac80050ef6097c2fe824f028903de56689d70205021604287e9131e2dbc07a86e3028636c46cf89e301ed050e002869b023a2b62042c143000a1e4c07a86e30d3602143f6898f028f2bcc1698b04810b00040a1879301ea1b8c3f4898f069a32645b780050d36047404241438f26050c15b8d17000a203c1f580010fc21dec41c85b923ba0c442da92e70c5a1bb405b414580021f8433682810e0a0d440ed833481eb1fa44c786e3000a1a6c08789d7159a2dbc08e8b09064a03d2096c77b0d9a19b438187051fa22d44792830f145a190c468411b825a000408d877b0cda1c0c382828d1fa23d141778b51010608ac8048f2482871b8c3f6898f16de001434d811d159904b6211824e823f00043bd8041197104761928248823700043f0877b0cda342c1a88335062e0f4436681db17550456064898f1932218c042410390c62c3a07bc8632335033e00086652ae5032e3f5899118924d62060c43b15c102fe56c914b15d90096000928d04120e841e180b880274a0400040058026009416883ab089a00040128013068e00140cc84fd07da274a012c025017e)) (q (ReplayFast.packedGroup 6 0x43c1ff4075800607140e9816903aa01d4019801303ba50e43f48ae113222c3c624880d080a02aa0eec1d50006071404081a98f6606a20eac1d3038a1c340018075002600cc0b3943902d22c3c3938d1f015700cc57089d70155074e00180330026071403a957e816327a405841c5838a004c0198b0f15c2186458441cf80260ffa055c9e9080e02aa0e6c0131e2d02ae89e80aa8397020438683d5095e0a1403881bb08f907160098003010203040c589d123ba17e409980f71ffe070c16f83d4838700cc0e0d4391b3d06fe3f081a3108904b6217842301ee016c036408d825a02320ded20717ed06ee33a822c800315ec00041b98806000203cc0790001027e04f8000816702cc00041b78502000205cc0b9000102de05b8000807300e400041b589fa00020d4d429000106963b6800080ab01540004193832600020cbc1970001068e4118000833f1344000419d869a00020cdc1fb000106665058000832b283c0004191836a00020c7c24300010636ab7800083172924000418990aa00020c1c3190001060612a800082fb11140004179896e00020bac4390001020e041800082ab055400040d381a600020b9cf450001005e00b8e6682e3360c000416b984a0002020c0410001059e1768000810f021c000415d9a0e00020a2c5170001050e00b8362827b516c0004133a3fa0002096c3530001048eaba8000823b52140004115a692000207fd17b000103f695e800081f34c4c00040f7a642000207ac1810001038e939800081c3005c20840dfa1f2000206dd0fb000103665d1800081a331c400040cb81c20002060c0df000102961aa80008133005c0fb4097802e07ca047c35b000102161ab800081030cac000407188360002037c4130001016e105800080970824000403d8742000201ac3a70001004e0008003065600d4009804b006601bc03886c502063d2c02d80010d8a19941958013125a17043f080e30a4200f42d580d30f0614740b58753012d01c6000806f00060cac01a8013006650e43f48997172201c403a810d00fa018ca1b860d28a901f6000832b0cce08c4aba87f080e300cca1c87e9131e2dbc4cb8b9115c2275c54f8af31616481c4f482a1044248445c387cf065201c203ac00101be49cc8ee84cb1ef901be000803500de19943629573095d01be001803500de043c08680751bda000203acb0b0fce265c5c88af3160a4664963892480df0004001832b006a004c019810f00de207c3ae959f0cce06c4257406fa8721fa44cb8b910b2e000c21f941300de50aca1b81ef2822262c0c884dc80df0004195805d00e9004e00083a704121db4009405180021cc43338ee306323d2201ac06f067a0004019806f014e014401a87e91322322c00180df021e112c633881f05861d7493991dd0bf212e4990911903c606c4214868080df000403e803300a250e43f4899717222644624800300de347c6cf884507d61c3415380810cda1dec00a8c71087e459c6338b050fc20df2040cb091916305c0198ae100af2c2c4f4805680df000401994390fd22644624800300de347a03ec00100660144a1c87e91322312400180df0b8e000419591dd108a106c8fe9507050a4b9c230847d016e12d4a50406f908a0fac02e81011849015e203894880a30004001832b00ae014400080030656292411b879300de00043668003065629240198ae1089233346338609160a170407e406f8fce2644645803300d3305c5708b0916160e1414f40518002000c195805100af292419e4051800600fc022c18f0fcd00fe0009485095d00ce00083a300060cac209803f06ae50a4ab7806b06aa023c10180d3257a00cc02281bf00a2137c71b847f09d620742e08a2280a30004034800308260cac1aa90491c8e0cb4922875d0101011600083a3000600fc1ec956e807f000400192bd067a0004022800300664af4584803f009f36c458740458002000c95e805e8067000400192bd0746104c0df88391f0e4acc248843f08b617240198098803f0004209832b0089001627480008007000c00f9439003e000c04a8001003e000c1bb805100ae001410484d10cca1b2402787d72bb20982002c7e70006007c04e800506620e4c38f8057010a264202bc0010006007c04e80050662282c06f8a490b8e47747a28595141e0e4c8cf84b91a22194c17440518006007c0524025953e0e7c542401f804a007c001803f87122a7a016c78507ae2752012c01f000639440018377003e012c00081bf228d007e001802d003e00b40128005037e0144000866500321b241768dd50412013c3eb803f086a152413090ef06c90146002807c805b000401280050006111c0288077263e26e43aa4029800201442dc91dd0bf210949c7802d1f510096002800300ae009401485790ea900a6014800280af001406c4025804a015c58580050fce265c5c8898f1932551c0028ad515b22b3c0688aca80af0014001805706ee01bc002936726e64f449bf843d28a101be00082090eda06fc037873b12b101be0008209247245d47fd88131e8a4124036836507764ef435a846280af009400283fe804b0014001837700a200bc024800123ba01ac186842519b6021c01281dd2a2a05d432394d080a326ac000402f8716117a002c00100060ddc002802f287202543668051019e082436d840106b9) (ReplayFast.packedGroup 6 0xfc01c402580d2000a00ac1b100ba064c065824e801f00cc00a8013001e009401a404582021182019c0130066025400a800f006b013c5844033806a003e007804480030004001400f801e000c040807f021e00cc00a80131ca21fa44c78c99019202740098e511b6100ce08780030102003c03f86e3002600cc010808680670054007869b00261f9c4c78c99035a1c7c04e402b8cda02043868079085e108c06f83f500d9005600a8044802f1b342dc8de1016e08a433881f923b9005600a8793002600ac3f38991132e26646248c59198e32040198817137e2a145848a9f15c242bc579824710161ca4021803b0b52248c43d854f002e19ec8c48467109900ce009800f00561f9c4cc8c81131e26446248c8b0dc600543c9869b046e02544df803316122b8490390af27f615943e7832706522bcc6a48143015d00ae001800f0cda1dec0d88015002600ac0b680ab002605b400180810e0610640c7820f0106146406d402b802a00ac0018081001e01fc37187930d36004c11b809525b626444c7899919163124640822f016a26fc5718af5215e112402693fb0aca228c3e783270652352404b80ae8057000c019807a802b1f9c4c88c49002a211200ec28703210056007802b0fce263c3c9869b00061b8c336877b036200540a384ae802b017c007877b0fce2644624800310da19b403780150832007202fc0350057017c02240018fc2020409e8001036e19bc015808c8133000c03780411072065a02fc003001e004c336877b023e394410a805d8362027c20c84750326032c051405783223ffc047402f802600941808b0a801f003c01780131ca206ba007c05707fe02a402e801300ae117c0178e510fd2263c64c800f09ea105a007c05700ba119401780131ca21fa44c88c8b182e165c4cb8b9118b2377c49a8c4908be003c59d8db1165d003e1848ffd05421abc347889d1216017c5528b332a2608840078fa105b20264923405f8d1e242c35f865114f2367c0af8aab116600ec1108cbf078e347c27181610b12128c2ed405d8026015c001802f00ba205c0e58d9e80bb1f9c4c88c4900060204037880b0e1a12bc011828508ea06ec528405780be015c02e80130fce263c54286ad1609015e02f802f002602cc40b87e91322265c6458b91182e01746cf8d1f054e2b8402b8b0880bb000c02e84af00e20a140b540b38fce264461a8003003e26444cb899918922e44640880b101e1c34153802f00be004c0638a85043600945848b0b153e2bcc0bf8ffd008634d44aa40ab8e6a051203dc081085e017406f807b02d5017e02f80a9805e004c0b68817000602046cf8d1f0e1a0fac0598e4708c201ee7ff80f480d310bc02e80df02d60a140664055856e015202fc02f0026000c7288d9f0e1a015609780a8805f00bc1ff8055005e08dc009879325b62644645806880ab00bc01ac05f000500be05580551ae2000c0c481e3005e00d43f38991132e322c5c8807a813b2a2c27a8b1680ab000c040806f007a066c04e80b9005e043467f402f80aa00d4009802f1b3d015602a80ab806a004c043c0951b3d015601a8013000606240f1803f1ae2367c66f931e807f000c04080870e6a00fa01ac0550e3e2cbc4f187270f2608dc0098003005e544c5fb844908ae2b9c01a9221000d02760ae819280ab015459d8b3313de004c11b80030eaa0a7c57680218042062201cc19b0312064c086803880eb011c00140558006129c023c11d23b900fe001811d00260204037803d0626066c0438193016602e477184c50a3208d41a5847500920154682826a806b02042178086806700fc001401380ea011c01980131f8e000c040809d08963e5c01a819f17ee0b4204ec033008e0d1c0098fc705ee01d404e810b0006020405582d1030a0b0c1a7844b1336215c63980e08157011c019844b0026113203ac047006602740098fc7068e042c3f48997133631ec6ef885700ea3e5c17b80ab081a36ec2a980d3058603861a3844b226a05ba069c033008e0d1c0098fc705ee0274085859701a60d1c225848c81a70d1c2259135199a11bc0c388728157011c03a8f970066004c04e87e91336215c0538fc70e421c8c2258033008e0d1c0098fc705ee0dfc00183bd1d7642140704075808e000c040818b0679011e019804701fe011c01980030102062c0e040478156011c3068177199a04a2023c1770252034c38f870d0156011c03a803302162c5c0b39439169e31ec0b4417781a61c7c055804700ea00cc009810b000602040c594390fd231ec132866d045e05a486480278eba009a0b4cae305062a82094c03315c1034e05580750066004c5768de7163902ae01980d32872367c0198075021e034c52280ab0e4e1c944eb8ae1160a44d46358e1527f605da069c0d3021e00cc07fcae1070a367a055c10f0155034e0238003010200d40cf810f0399018e585843d1619011e03180470385018e03180030102011c0d44063800602040c581ce808f018c01980d3148a2a7c03a801313ae2c145858f53008d02ae0098b0e80c7034c0558075002600cca1c810901fe1c44031818323b903fe03a801300662aac4f78b3b163a076457f40d381561c3403a80130006020401a8199009606340d280ff0d2e131c29d87e701a6265c87e81e6815702ac0098075006604a420b40ab8026))) (q (q (ReplayFast.packedGroup 6 0x4bc0a480d7001629d44ab8c8b110a448c37981e304de02948ee946f00a611d423d857d1bed006600080210241003e007801380020482007c001001a003c092860d0b06067408280e90ca2024a007c001033a04442418839020a03a432881b30bfa113c0078157044228cc46d8c59172229d46c081490eba093c09380c7078e0bac3e1400f807a006a006c00104b5001e000814c800b000409540038102384a000c007067a001c00980770002000c3f7898f1932004c1a2800d02760b0a001c00705a2003c012800f000e0d1c16880010026000c015816d01ce0b44001802b1f2e08840098cd50462048c1d981e3000a05f2007c0070002000c06c8f9705a200b4234800f258a0dba007c00301b208c40ad91dd024602840c14007800e000400780130129003e001801301b23942003c01f0032009c0078001000e00c4019824700261fa44cc8c81137e2644624802f00462d02019c7e9132231245758dbf15d9008e11381c88033006400fc0070006020400080270fd2263c64c81850045006600080070006020400c8027001e004c3f48999190226fc4c789911892040c00680671b7e004c547801f163500c6009800301021b140158ff7019e05b406f806d01960212013c00f0fd22644624810f14ca001c0a88000803f2aa40328afc801f00040038003001e009c00f8031161e1d7c36281b50ef6076c7bf805105821af2018cae1005f004c3f48999190226fc123802e803f0004003800f0026000c00f8032805f44ec05840278026000c013816d005e12ba013c0810096059c08a9048803f02ec3868166801f0004003800d0fd2263c64c801f001e008e0098b0509ea2a12007c007003e000400687e9131e32640018013133232044df800f0192488413a80810032265c6638677004610fc293881f1042319c3b4861315422bd43478043120a210c3ca8d9e8047020401191dc803f000c10a8078801f020400c86650ebe1b14398877b03b63dfc03c87030d7a217c5ab83ce801b000c0408184800f001c007801f0002000c007800726e6003406c808123ba17f4035805b01f204240c0821502e10036a09942b087a47e2003c00f0fd2266c42b803100724c1c3098611000e2c3c13a8ae1048e44d40de803e800f00c400787e900724c1c30886131336215c000802704ea001c1239135001a00fea0982f51da1001e3f493070c22184c4cb8ddf132231240008f1915d2273c89c8007046e02f2013c667000647e4013881e807300c400780010006036401c8b0f1616275c7a9922117ee44f422b803f0d6d00e6000800301b2003c05e4031801e00c401c957e8063000c0188000807f2a7c0098a850fd2263c5b78997172251fc62f8e530d52196c3c680ed0d3d00e60018001002610bc096910102a500d606f808101a20f840a79414803f018c587400f801e007c000801300065014015803382da4774017c06b00b6036a015c04b0da606e444c8753019603da007c001000606d40078001036a007c3f489991902263c5b789971722004c01589bf005e2c2c5428a9f226e51fc9039211199a353c3dd89950f9e0ca4077836912322bca017c0010e6206d400f8013000605b411881230b7205e4002805b23b900ae00081b5003e1e4c3f4899718b2004c0018ae915362a04570806915be3ff4021830905420884122829d1859007e000800301b2007c078802e803f1fa40008003131e3264015802d1616007c58281d10591007e000800301b22a7c23287930fd2265c62c801f1ffa2bcc021947f05420c242a1402d81e20002015c01301e22a12007c10d00f90026336808100f2384c257802d08e90006007833d001e00047e3800900560dbc22589288057003c01980011f8e029c009834500120d1c1ce87e9131e32645b7899119160dfc001808100fe112c1618e0101e60c9c194881f18ce385c3e787d10b46035401587a1093619f2019c0090002003c02c40259f8e112c5fb40098012043c00780011f8e004c1a28003006602fc3f4898f193213d4161846d02f60a5a004c00f014e0b443288001000611a40108c5f1f2d0006007800900020184007802506de00040048013068a0d1c1ce87e9006a00e47cb89e9132e331c3c985b90896274c6668c7304ee1dcc304937709a618ca01cc6cd0896319c40f82c308da1d743f0831704e202da004c001006a003c009834501323e5c05f82771ad2263c4cc8c99190200e40218839000601bc3f085b9025e00dc00892b3034e04640758f3b0b61000601a800f004a0dbc009834506fe0004161803f068e1f9c4c78b6f193238540048f970896274c07992111c0231cc13b87730652135427f40098026003c1a28035004a0004161803f0fce263c64c8b6f068e0e7434d836f06fe08dc22589d301e638041b98773064e0ca413b84d5001100fe0078013068a00d401280010586026405f8f970fd22664640898f193203cc232836f1c2e09dc1d780430272046413981631126467201ac025006a003c0894035801e0094009834500663e5c1f18b91132e35a2019c02100050096009800f068a000c0408025006601fc03b82c31b0a13d2019c025001e004c1a282d100660d1c1ce87e9131e326403a8f97006a00e627a82c2806b004c1a28347073a029c2dc844b199a08843dd8609277632fa019c03300aa000a019c003023a) (ReplayFast.packedGroup 5 0x44009800702ae056408881d7002b05940924013800204840088001001a004c040807f024a183425680110002004c040807f024a0034093800702ae01bc07e8111008603cc1c3825d18ce031421f8056802700040908001021e120c039800b000e0394008800702ea01fa003c011000202240008121002200040068007010201fc09280210859001e000812100220004241800d01d2004c0d9844f000e052c01e80290841001e002800f000e35649348d75027e050429188ea8027003c002801100021c3438f816701d10046000800f0abe002c000800f000a04140d080130292005406c8010802b000400c4013801600040d08105002a04240c191dd002500560078001002900460088156802b03642c7401183fe29d2007c00b000204c2005c0010242002c0818001001e043c0ef801b0841003e0028001002e0204007811101d2002c41c806f024e043c00881250c1a160c0798d63125624cc6458887003a055c1c38043022e031404781e322460524336877b01f6005200ec00b0082065a008c00b002e003c01b85b9025e11d4008801f003a02da00fc4eb29fa405200bc001002e055c241800f0222006c06e81248037002c00787e10b7206dc05b866f0ae1005e00080050906003c088800b0036052c2218017024a351446b8c4905c2319c08d401780161b3400785b91bc201240b980168037002c3668313008220e48df87cb0afe022a007c001033a052c087800f1bce0492007c0050002003c074800b0fc2038c0df81a30972269c0a480d709e5003e00085c7021e003c0ce814b0016120c22181b3049a108400284430fc204d2007c001000a002c366810f0036062c06b8239063605cc292809a80170004090800f003e002c015808123ba01c402d80f48017000409080010906002c00f84b280170004005801f001e06d439886670eba47742fe805b078605cc1fd80f4803f03c400740199d92120a007c00102420004007814b0046007c00c80810bfa274c3ae800b1c8a47740c780830ce606c2011c0010032003c082801303be011c1f4401f80020064007801f02420004040814b021e03048ee85f900e204cc07b89d31ffe1d740058c3d08fa1c1c8b38090803f0064040818b0025006600080050032055c007814b090654ac1084019800204840008007000a043c007814b0906006400d811108860fcc08280e90ca206cc04a82a11be623ac30986110d7e00ec0d5893c803703040c585c723ba05cc2ca919f0329006600084b0801f00040908001020a0034007801902ae0674088801b024a160c1b8812680370004002819d020a03a40ab806f010220e432880550b72)) (q (ReplayFast.packedGroup 3 0x269c4d4894f1bbe258c8918ff1279e2ebc184881f038e15cc14a81068027000400380051bc603a2004c00f1d96001e00180010291000e00080030296005c0928de70006001c040801300121cec82480df006a053ca54816b18ea1bec15a40098022001c001808121660f6406f8044800700040088009002e0494003866d18ce432421f875d0006027a004c0110012001a00bc011000e020403f4007801e001400084830026001c0ab81b3089e005c0a5824d07e60bdc8bf913d1eda23e447b826f1afe238c9088d4b1a9e386c639908d01d6085c09b80ad02aa08ec090849902e6020c06140178002120c00681210002) (ReplayFast.packedGroup 1 0x20484001800b000209a4281800f000e00040088005001a05646ed8014800b000c000800b000a001c007800901d2003413481270026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  intro h27 h42 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h110 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3100 u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3942,Z878,Z878⟩,Z1493,(R u112 (R u110 Z2371 110) 112)⟩,⟨⟨(R u71 Z303 71),Z3432,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4019,Z1035,Z1035⟩,Z1622,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,⟨Z1190,(R Z4110 u100 100),Z1190,Z1190⟩,(R (R Z1823 u44 44) u52 52),Z2745⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1380 27),(R Z2060 u100 100),Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z907 27),Z3960,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1516,(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z4038,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2613⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,⟨(R u57 Z1225 57),Z4130,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,Z2765⟩,⟨⟨(R u71 Z730 71),Z3873,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,(R (R Z2193 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z974 u52 52),Z3980,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u27 Z1535 27),(R u112 (R u110 Z2474 110) 112)⟩,⟨⟨(R u65 Z411 65),Z3545,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4058,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1715 u42 42),Z2645⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,⟨(R Z1293 u58 58),Z4158,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2788⟩,⟨⟨Z786,Z3904,Z786,Z786⟩,Z1439,(R u112 Z2256 112),Z2906⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3375,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z3998,Z996,Z996⟩,(R (R Z1585 u91 91) u127 127),(R u57 Z2506 57)⟩,⟨⟨Z466,Z3589,Z466,Z466⟩,⟨(R u71 Z1152 71),(R Z4091 u42 42),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,(R Z2699 u100 100)⟩,⟨⟨(R u6 Z641 6),Z3801,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1328 27),(R u71 Z1991 71),(R u63 Z2808 63)⟩,⟨⟨Z840,Z3922,Z840,Z840⟩,(R Z1476 u125 125),(R u110 Z2311 110),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3946,Z886,Z886⟩,Z1499,Z2382⟩,⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4023,Z1045,Z1045⟩,Z1629,Z2577⟩,⟨⟨(R Z526 u91 91),Z3645,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1196,(R Z4116 u42 42),Z1196,Z1196⟩,Z1857,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1384 27),(R u57 Z2081 57),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3302 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3966,Z928,Z928⟩,Z1520,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z376 1),Z3505,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4043,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z569,Z3716,Z569,Z569⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4136,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1902 u69 69),Z2770⟩,⟨⟨Z745,Z3877,Z745,Z745⟩,Z1416,Z2202,Z2887⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3324,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z978,Z3984,Z978,Z978⟩,(R u63 (R u27 Z1541 27) 63),(R u112 Z2479 112)⟩,⟨⟨Z424,Z3563,Z424,Z424⟩,⟨(R u7 Z1122 7),Z4077,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,Z2677⟩,⟨⟨Z610,Z3773,Z610,Z610⟩,⟨Z1301,Z4163,Z1301,Z1301⟩,(R u70 Z1950 70),Z2793⟩,⟨⟨(R u1 Z802 1),Z3908,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1453 u61 61),Z2265,Z2910⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4004,Z1001,Z1001⟩,Z1608,(R u121 Z2522 121)⟩,⟨⟨Z473,Z3596,Z473,Z473⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,Z1784,Z2704⟩,⟨⟨(R Z656 u46 46),Z3817,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u27 Z1336 27),(R u71 Z2002 71),(R u63 Z2815 63)⟩,⟨⟨Z854,Z3928,Z854,Z854⟩,(R Z1480 u125 125),(R u112 (R u110 Z2357 110) 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3952,Z895,Z895⟩,Z1506,(R u63 Z2396 63)⟩,⟨⟨Z315,Z3456,Z315,Z315⟩,⟨(R Z1056 u69 69),Z4028,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,(R Z2588 u122 122)⟩,⟨⟨Z532,Z3654,Z532,Z532⟩,⟨Z1204,(R Z4120 u42 42),Z1204,Z1204⟩,(R Z1874 u5 5),Z2755⟩,⟨⟨(R u7 Z706 7),Z3859,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1388,Z2158,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z88,(R u112 Z3306 112),Z88,Z88⟩,⟨(R Z948 u91 91),Z3970,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1526,(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨(R u1 Z385 1),Z3512,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z4049,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2626⟩,⟨⟨Z577,Z3722,Z577,Z577⟩,⟨(R u121 Z1260 121),Z4148,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1915 6),Z2780⟩,⟨⟨(R u112 Z769 112),Z3895,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1420,(R Z2219 u105 105),Z2895⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3333,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z3990,Z984,Z984⟩,(R u63 Z1549 63),(R u57 Z2490 57)⟩,⟨⟨(R Z446 u42 42),Z3569,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1745 u100 100),Z2684⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,Z1309,(R u7 Z1967 7),Z2800⟩,⟨⟨Z814,Z3914,Z814,Z814⟩,Z1457,Z2287,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4008,Z1013,Z1013⟩,(R Z1613 u64 64),(R u121 Z2529 121)⟩,⟨⟨Z481,Z3603,Z481,Z481⟩,⟨Z1174,Z4100,Z1174,Z1174⟩,(R Z1795 u100 100),(R Z2721 u61 61)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3825,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R u27 Z1346 27) u59 59),Z2011,(R u63 Z2820 63)⟩,⟨⟨Z863,Z3932,Z863,Z863⟩,Z1484,(R u110 Z2361 110),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3206 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z900 27),(R Z3956 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1511,(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3477,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z4034,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,(R Z2593 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3661,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1213,Z4126,Z1213,Z1213⟩,Z1884,Z2760⟩,⟨⟨(R u71 Z723 71),Z3863,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1392,Z2181,Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u112 Z3310 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3974,Z952,Z952⟩,Z1531,(R u112 Z2470 112)⟩,⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2641⟩,⟨⟨Z583,Z3737,Z583,Z583⟩,⟨Z1280,Z4153,Z1280,Z1280⟩,(R u70 Z1935 70),Z2784⟩,⟨⟨Z777,Z3900,Z777,Z777⟩,(R Z1425 u91 91),(R u112 Z2250 112),Z2901⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,(R Z3994 u42 42),Z990,Z990⟩,Z1562,(R u57 Z2499 57)⟩,⟨⟨Z457,Z3575,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4086,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1751,(R Z2694 u100 100)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u7 Z1976 7),Z2804⟩,⟨⟨(R u65 Z828 65),(R Z3918 u42 42),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,(R (R Z2300 u46 46) u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4012,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,Z2548⟩,⟨⟨Z496,Z3616,Z496,Z496⟩,⟨Z1184,(R Z4106 u100 100),Z1184,Z1184⟩,Z1803,Z2730⟩,⟨⟨(R u70 Z676 70),Z3829,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1376 27),(R Z2035 u48 48),Z2829⟩,⟨⟨Z872,Z3936,Z872,Z872⟩,Z1488,(R u112 (R u110 Z2366 110) 112),Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3101 u122 122),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z880,Z3943,Z880,Z880⟩,Z1494,(R u110 Z2372 110)⟩,⟨⟨(R u71 Z308 71),Z3434,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,(R Z4020 u100 100),Z1037,Z1037⟩,Z1623,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z521 u91 91),Z3635,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1191,(R Z4111 u100 100),Z1191,Z1191⟩,(R (R Z1824 u44 44) u52 52),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3835,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1381 27),(R u57 Z2076 57),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z913 27),Z3961,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1517,(R u112 Z2415 112)⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨(R u6 Z1074 6),Z4039,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z564,Z3690,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4133,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,Z2766⟩,⟨⟨(R u71 Z732 71),Z3874,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,(R (R Z2194 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨(R Z975 u52 52),Z3981,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u63 Z1538 63),(R u112 (R u110 Z2475 110) 112)⟩,⟨⟨(R Z417 u105 105),Z3546,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1116 7),Z4059,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1718 u42 42),Z2646⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),Z4159,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u110 (R u70 Z1946 70) 110),Z2790⟩,⟨⟨Z792,Z3905,Z792,Z792⟩,Z1440,Z2259,Z2907⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3376,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4001,Z998,Z998⟩,(R (R Z1586 u91 91) u127 127),Z2511⟩,⟨⟨Z468,Z3591,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,Z2700⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1330 27),(R u71 Z1994 71),(R u63 Z2811 63)⟩,⟨⟨Z845,Z3925,Z845,Z845⟩,(R Z1477 u125 125),Z2317,(R (R Z3050 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3947,Z889,Z889⟩,Z1500,Z2393⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4025,Z1048,Z1048⟩,Z1633,Z2579⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,⟨Z1198,(R Z4117 u42 42),Z1198,Z1198⟩,Z1860,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1385 27),(R u57 Z2083 57),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3303,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3967,Z931,Z931⟩,Z1522,(R u112 (R u110 Z2462 110) 112)⟩,⟨⟨(R u1 Z377 1),Z3508,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4044,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),(R Z2620 u59 59)⟩,⟨⟨Z574,Z3718,Z574,Z574⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1903 u69 69),Z2771⟩,⟨⟨Z751,Z3878,Z751,Z751⟩,Z1417,Z2214,Z2890⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3325,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z979,Z3987,Z979,Z979⟩,(R u63 Z1543 63),(R u112 Z2480 112)⟩,⟨⟨Z427,Z3564,Z427,Z427⟩,⟨(R u7 Z1124 7),(R Z4078 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,Z2678⟩,⟨⟨Z612,Z3775,Z612,Z612⟩,⟨Z1303,Z4165,Z1303,Z1303⟩,(R u110 (R u70 Z1951 70) 110),Z2794⟩,⟨⟨(R u1 Z804 1),Z3911,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1454 u61 61),(R u112 Z2268 112),Z2911⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4005,Z1002,Z1002⟩,(R Z1609 u64 64),(R u121 Z2523 121)⟩,⟨⟨Z474,Z3598,Z474,Z474⟩,⟨Z1163,Z4097,Z1163,Z1163⟩,Z1786,Z2706⟩,⟨⟨(R u70 Z661 70),Z3818,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1339 27),(R u71 Z2003 71),(R u63 Z2817 63)⟩,⟨⟨Z856,Z3929,Z856,Z856⟩,Z1481,(R u112 (R u110 Z2358 110) 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u110 Z3198 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3953,Z896,Z896⟩,Z1508,(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3469,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z4029,Z1057,Z1057⟩,Z1637,(R Z2589 u122 122)⟩,⟨⟨Z538,Z3656,Z538,Z538⟩,⟨Z1207,(R Z4121 u42 42),Z1207,Z1207⟩,(R Z1875 u5 5),Z2756⟩,⟨⟨(R u71 Z714 71),Z3860,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R u110 Z2161 110),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3307 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z949 u91 91),Z3971,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1528,(R u112 Z2466 112)⟩,⟨⟨(R u1 Z386 1),Z3514,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4050,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),Z2627⟩,⟨⟨Z578,Z3724,Z578,Z578⟩,⟨(R u121 Z1261 121),Z4149,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),Z2781⟩,⟨⟨Z771,Z3896,Z771,Z771⟩,Z1421,(R Z2220 u105 105),Z2896⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3335,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z986,(R Z3991 u100 100),Z986,Z986⟩,(R u63 Z1550 63),(R u57 Z2493 57)⟩,⟨⟨Z450,Z3570,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4083,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2686⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,Z1312,(R u7 Z1968 7),Z2801⟩,⟨⟨(R u65 Z821 65),(R Z3915 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1459,Z2289,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4009,Z1019,Z1019⟩,Z1614,(R u121 Z2531 121)⟩,⟨⟨(R u27 Z484 27),Z3613,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1176,(R (R Z4102 u42 42) u100 100),Z1176,Z1176⟩,(R Z1796 u100 100),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3826,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1347 27) u59 59),Z2017,(R u63 Z2821 63)⟩,⟨⟨Z866,Z3933,Z866,Z866⟩,Z1485,(R u110 Z2362 110),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 Z3231 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,(R Z3957 u42 42),Z902,Z902⟩,Z1512,(R u112 Z2409 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3479,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z4035,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2594⟩,⟨⟨(R Z553 u44 44),Z3663,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1216,Z4127,Z1216,Z1216⟩,Z1886,Z2761⟩,⟨⟨(R u71 Z726 71),Z3864,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1393,Z2183,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3312 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z3975,Z957,Z957⟩,Z1532,(R u112 Z2471 112)⟩,⟨⟨(R u65 Z402 65),Z3521,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,Z2642⟩,⟨⟨Z587,Z3739,Z587,Z587⟩,⟨Z1286,Z4154,Z1286,Z1286⟩,(R u70 Z1938 70),Z2785⟩,⟨⟨(R u112 Z778 112),Z3901,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1426 u91 91),Z2252,Z2902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3351,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z3995,Z992,Z992⟩,Z1563,(R u57 Z2502 57)⟩,⟨⟨Z459,Z3577,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4087,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,(R Z2696 u100 100)⟩,⟨⟨(R Z631 u69 69),Z3789,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1320 u122 122),(R u7 Z1977 7),Z2805⟩,⟨⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R (R Z2301 u46 46) u61 61),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z4015,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1619,Z2560⟩,⟨⟨Z501,Z3617,Z501,Z501⟩,⟨Z1186,(R Z4107 u100 100),Z1186,Z1186⟩,(R (R Z1820 u44 44) u52 52),Z2736⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3830,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u27 Z1377 27),(R u112 Z2039 112),Z2833⟩,⟨⟨Z873,Z3939,Z873,Z873⟩,Z1490,(R u112 (R u110 Z2367 110) 112),Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3102 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3944,Z882,Z882⟩,Z1496,(R u110 Z2374 110)⟩,⟨⟨(R u71 Z309 71),Z3437,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,(R Z4021 u42 42),Z1039,Z1039⟩,Z1624,Z2570⟩,⟨⟨(R Z524 u91 91),Z3641,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1193,(R Z4113 u42 42),Z1193,Z1193⟩,(R (R Z1825 u44 44) u52 52),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3837,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1382 27),(R u57 Z2078 57),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z916 27),Z3962,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1518,Z2419⟩,⟨⟨(R u1 Z370 1),Z3498,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4041,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z565,Z3692,Z565,Z565⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4134,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1900 u69 69),Z2767⟩,⟨⟨Z735,Z3875,Z735,Z735⟩,Z1414,(R (R Z2195 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨(R Z976 u52 52),Z3982,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u27 Z1539 27),(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨Z421,Z3547,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2674⟩,⟨⟨(R Z602 u5 5),Z3763,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),Z4160,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2791⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1450 u61 61),(R u112 Z2261 112),Z2908⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3378,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z4002,Z999,Z999⟩,Z1587,(R u121 Z2516 121)⟩,⟨⟨Z469,Z3593,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4093,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1772,Z2701⟩,⟨⟨(R u6 Z647 6),Z3805,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1333 27),(R u71 Z1997 71),Z2813⟩,⟨⟨Z847,Z3926,Z847,Z847⟩,(R Z1478 u125 125),(R (R Z2328 u105 105) u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3948,Z892,Z892⟩,Z1502,(R u63 Z2394 63)⟩,⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4026,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2583⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,⟨Z1200,(R Z4118 u42 42),Z1200,Z1200⟩,Z1866,Z2753⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1386,(R u110 Z2154 110),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3304 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3968,Z937,Z937⟩,Z1523,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨(R u1 Z379 1),Z3509,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4045,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2623⟩,⟨⟨Z575,Z3719,Z575,Z575⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1905,Z2776⟩,⟨⟨(R Z761 u48 48),Z3879,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1418,(R Z2217 u105 105),Z2891⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z3988,Z981,Z981⟩,(R u63 Z1544 63),(R u112 Z2486 112)⟩,⟨⟨Z433,Z3566,Z433,Z433⟩,⟨(R u7 Z1126 7),(R Z4079 u42 42),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1741 u100 100),Z2680⟩,⟨⟨Z613,Z3776,Z613,Z613⟩,Z1306,Z1958,Z2796⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1455,(R Z2273 u100 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4006,Z1003,Z1003⟩,(R Z1610 u64 64),(R u121 Z2525 121)⟩,⟨⟨(R u27 Z477 27),Z3601,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1168,Z4098,Z1168,Z1168⟩,Z1789,Z2712⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2004 71),Z2818⟩,⟨⟨Z858,Z3930,Z858,Z858⟩,Z1482,(R u112 (R u110 Z2359 110) 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u110 Z3200 110),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3954,Z897,Z897⟩,Z1509,(R u63 Z2399 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3470,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z4030,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,(R Z2591 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3658,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1210,Z4123,Z1210,Z1210⟩,Z1879,Z2758⟩,⟨⟨(R u71 Z717 71),Z3861,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R (R Z2167 u105 105) u122 122),Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3308,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z950 u91 91),Z3972,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1529,(R u112 Z2468 112)⟩,⟨⟨Z391,Z3515,Z391,Z391⟩,⟨(R u70 Z1099 70),(R Z4051 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),Z2630⟩,⟨⟨Z579,Z3733,Z579,Z579⟩,⟨(R Z1263 u91 91),Z4150,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1921 6),Z2782⟩,⟨⟨(R u112 Z772 112),Z3897,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1422 u91 91),Z2221,Z2897⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3337,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z988,(R Z3992 u100 100),Z988,Z988⟩,(R u63 (R u27 Z1552 27) 63),(R u57 Z2496 57)⟩,⟨⟨Z451,Z3572,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1748,Z2688⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2802⟩,⟨⟨(R u65 Z824 65),(R Z3916 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1460,(R (R Z2297 u46 46) u61 61),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3410,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1022,Z4010,Z1022,Z1022⟩,Z1615,(R u121 Z2532 121)⟩,⟨⟨(R u27 Z490 27),Z3614,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1178,(R Z4103 u100 100),Z1178,Z1178⟩,(R Z1797 u100 100),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3827,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1348 27) u59 59),Z2023,(R u63 Z2823 63)⟩,⟨⟨Z868,Z3934,Z868,Z868⟩,Z1486,(R u110 Z2363 110),Z3086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z903 27),(R Z3958 u42 42),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1513,(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4036 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2607⟩,⟨⟨Z556,Z3668,Z556,Z556⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4128,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1889,Z2762⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1394,Z2188,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,Z3976,Z972,Z972⟩,Z1533,(R u112 (R u110 Z2472 110) 112)⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1699,Z2643⟩,⟨⟨Z590,Z3750,Z590,Z590⟩,⟨(R Z1291 u58 58),Z4155,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u110 (R u70 Z1940 70) 110),Z2786⟩,⟨⟨(R u112 Z781 112),Z3902,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1428,Z2253,Z2903⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3372,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z3996,Z993,Z993⟩,(R (R Z1582 u91 91) u127 127),(R u57 Z2503 57)⟩,⟨⟨Z460,Z3578,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4088,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,(R Z2697 u100 100)⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2806⟩,⟨⟨(R u65 Z832 65),Z3920,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,(R Z2302 u61 61),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3417,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4016,Z1032,Z1032⟩,Z1620,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z504,Z3619,Z504,Z504⟩,⟨Z1187,(R Z4108 u100 100),Z1187,Z1187⟩,(R Z1821 u44 44),Z2739⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3831,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u27 Z1378 27),(R u112 Z2045 112),Z2835⟩,⟨⟨Z875,Z3940,Z875,Z875⟩,Z1491,(R u112 (R u110 Z2368 110) 112),Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3104 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3945,Z884,Z884⟩,Z1497,(R u110 Z2380 110)⟩,⟨⟨(R u71 Z310 71),Z3439,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4022,Z1041,Z1041⟩,Z1628,Z2573⟩,⟨⟨(R Z525 u91 91),Z3642,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1194,(R Z4114 u42 42),Z1194,Z1194⟩,Z1852,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3839,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1383 27),(R u57 Z2080 57),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3301,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3965,Z921,Z921⟩,Z1519,Z2421⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4042,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1658 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z568,Z3696,Z568,Z568⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4135,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1901 u69 69),Z2768⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,Z1415,(R Z2196 u59 59),Z2886⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨(R Z977 u52 52),Z3983,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u27 Z1540 27),(R u112 (R u110 Z2477 110) 112)⟩,⟨⟨Z422,Z3550,Z422,Z422⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2675⟩,⟨⟨Z609,Z3769,Z609,Z609⟩,⟨Z1297,Z4162,Z1297,Z1297⟩,(R u110 (R u70 Z1949 70) 110),Z2792⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1451 u61 61),(R u112 Z2262 112),Z2909⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4003,Z1000,Z1000⟩,Z1595,(R u121 Z2519 121)⟩,⟨⟨Z472,Z3595,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4095,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2703⟩,⟨⟨(R u6 Z650 6),Z3806,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1334 27),(R u71 Z2000 71),(R u63 Z2814 63)⟩,⟨⟨Z849,Z3927,Z849,Z849⟩,(R Z1479 u125 125),(R u112 (R u110 Z2356 110) 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3951,Z894,Z894⟩,Z1505,Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4027,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2586⟩,⟨⟨Z529,Z3653,Z529,Z529⟩,⟨Z1202,(R Z4119 u42 42),Z1202,Z1202⟩,Z1869,Z2754⟩,⟨⟨(R u7 Z704 7),Z3858,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1387,(R u110 Z2156 110),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3305,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u91 91),Z3969,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1525,(R u112 (R u110 Z2464 110) 112)⟩,⟨⟨(R u1 Z383 1),Z3510,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z4046,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1676 65),Z2625⟩,⟨⟨Z576,Z3721,Z576,Z576⟩,⟨(R u121 Z1252 121),Z4147,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2777⟩,⟨⟨(R Z763 u48 48),Z3881,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1419,(R Z2218 u105 105),Z2892⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3331,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z982,Z3989,Z982,Z982⟩,(R u63 (R u27 Z1547 27) 63),Z2488⟩,⟨⟨(R Z443 u42 42),Z3568,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1742 u100 100),Z2682⟩,⟨⟨Z616,Z3778,Z616,Z616⟩,Z1307,(R u7 Z1965 7),Z2797⟩,⟨⟨(R u1 Z808 1),Z3913,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1456,Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4007,Z1004,Z1004⟩,(R Z1612 u64 64),(R u121 Z2528 121)⟩,⟨⟨(R u27 Z480 27),Z3602,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1172,Z4099,Z1172,Z1172⟩,(R Z1794 u100 100),Z2713⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1345 27) u59 59),Z2005,Z2819⟩,⟨⟨Z860,Z3931,Z860,Z860⟩,Z1483,(R u110 Z2360 110),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u110 Z3204 110),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,(R Z3955 u100 100),Z898,Z898⟩,Z1510,(R u63 Z2401 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4032,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,(R Z2592 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3660,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1212,Z4125,Z1212,Z1212⟩,Z1881,Z2759⟩,⟨⟨(R u71 Z720 71),Z3862,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,Z2170,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u112 Z3309 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3973,Z951,Z951⟩,Z1530,(R u112 Z2469 112)⟩,⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),(R Z4052 u42 42),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1687 u105 105),Z2639⟩,⟨⟨Z580,Z3735,Z580,Z580⟩,⟨Z1269,Z4151,Z1269,Z1269⟩,(R u6 Z1924 6),Z2783⟩,⟨⟨(R u112 Z775 112),Z3899,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1423 u91 91),(R Z2222 u105 105),Z2898⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,(R Z3993 u42 42),Z989,Z989⟩,(R u63 (R u27 Z1553 27) 63),(R u57 Z2497 57)⟩,⟨⟨Z453,Z3574,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4085,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2691⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u7 Z1974 7),Z2803⟩,⟨⟨(R u65 Z826 65),(R Z3917 u42 42),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,(R (R Z2299 u46 46) u61 61),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3412,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z4011,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1617,Z2541⟩,⟨⟨(R u27 Z493 27),Z3615,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1181,(R Z4104 u100 100),Z1181,Z1181⟩,Z1800,Z2729⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3828,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1375,(R Z2033 u48 48),(R u63 Z2824 63)⟩,⟨⟨Z870,Z3935,Z870,Z870⟩,Z1487,(R u110 Z2365 110),Z3087⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z35,Z35⟩,⟨Z905,Z3959,Z905,Z905⟩,Z1514,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3489,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4037 u42 42),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1649 1),Z2610⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,⟨(R u57 Z1223 57),Z4129,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2764⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1395,(R (R Z2191 u44 44) u59 59),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u52 52),Z3979,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1534,(R u112 (R u110 Z2473 110) 112)⟩,⟨⟨(R u65 Z408 65),Z3524,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,Z1705,Z2644⟩,⟨⟨Z596,Z3754,Z596,Z596⟩,⟨(R Z1292 u58 58),Z4156,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2787⟩,⟨⟨(R u112 Z784 112),Z3903,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1430,(R u112 Z2255 112),Z2904⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3373,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3997,Z995,Z995⟩,(R (R Z1583 u91 91) u127 127),(R u57 Z2505 57)⟩,⟨⟨Z463,Z3579,Z463,Z463⟩,⟨(R u71 Z1150 71),(R Z4090 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,(R Z2698 u100 100)⟩,⟨⟨(R u6 Z638 6),Z3792,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1327 27),(R u71 Z1988 71),Z2807⟩,⟨⟨(R u65 Z835 65),Z3921,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1475,(R u110 Z2304 110),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3425,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4018,Z1034,Z1034⟩,Z1621,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z507,Z3620,Z507,Z507⟩,⟨Z1189,(R Z4109 u100 100),Z1189,Z1189⟩,(R Z1822 u52 52),Z2742⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,(R u27 Z1379 27),(R u112 Z2051 112),Z2836⟩,⟨⟨Z876,Z3941,Z876,Z876⟩,Z1492,(R u112 (R u110 Z2369 110) 112),(R Z3099 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
